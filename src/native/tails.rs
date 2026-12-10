//! Shared exit paths (decision 10618). Core W writes every drop, so each `?` exit carries its
//! own ladder of `destroy`s, and each call that may unwind its own copy of the enclosing
//! `on_abort` guards; two exits leaving the same bindings run the same code, written again.
//! This pass gives them one copy, as rustc's drop trees do while building MIR: the value an
//! exit hands on is moved into the shared return local (or the function's one unwind local) as
//! soon as it is computed, so the exits' tails become the same code, and then blocks that run
//! the same statements with the same successors are merged, bottom up. Runs after the unwind
//! pass, on every function but step functions, whose blocks their frames' states name.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::fmt::Write as _;

use crate::native::mir::{
    BasicBlock, BlockId, LocalId, MirFn, MirTy, Operand, Place, Rvalue, Stmt, Terminator,
};
use crate::native::visit::{
    Access, block_temps, remove_unreached, stmt_locals_mut, successors, targets_mut,
    term_locals_mut, visit_stmt, visit_term,
};

pub fn share(fns: &mut [MirFn]) {
    for f in fns.iter_mut().filter(|f| f.step.is_none()) {
        route_unwinds(f);
        hoist_moves(f);
        merge_blocks(f);
    }
}

/// The local `p` is, when it is one whole.
fn whole(p: &Place) -> Option<LocalId> {
    p.proj.is_empty().then_some(p.local)
}

/// Every return of an unwind held in a local hands it through one local of the function, so
/// the returns read the same local and the paths to them differ only in the move into it.
fn route_unwinds(f: &mut MirFn) {
    let shared = LocalId(u32::try_from(f.locals.len()).expect("local count"));
    let mut routed = false;
    for b in &mut f.blocks {
        if let Terminator::Return {
            unw: Some(u @ Operand::Place(_)),
            ..
        } = &mut b.term
        {
            let from = std::mem::replace(u, Operand::local(shared, MirTy::Ptr));
            (b.stmts).push(Stmt::Assign(
                Place::local(shared, MirTy::Ptr),
                Rvalue::Use(from),
            ));
            routed = true;
        }
    }
    if routed {
        f.locals.push(MirTy::Ptr);
    }
}

/// Per local of `f`, whether no pointer to it is taken or lent anywhere, so that only the
/// statements naming it read or write it.
fn private(f: &MirFn) -> Vec<bool> {
    let mut out = vec![true; f.locals.len()];
    for b in &f.blocks {
        let mut note = |l: LocalId, a: Access| {
            if matches!(a, Access::Addr | Access::Lend) {
                out[l.0 as usize] = false;
            }
        };
        for s in &b.stmts {
            visit_stmt(s, &mut note);
        }
        visit_term(&b.term, &mut note);
    }
    out
}

/// A whole move `dst = src` between two locals no pointer reaches.
fn as_move(s: &Stmt, private: &[bool]) -> Option<[LocalId; 2]> {
    let Stmt::Assign(d, Rvalue::Use(Operand::Place(s))) = s else {
        return None;
    };
    let ls = [whole(d)?, whole(s)?];
    ls.iter().all(|l| private[l.0 as usize]).then_some(ls)
}

fn touches(s: &Stmt, ls: [LocalId; 2]) -> bool {
    let mut hit = false;
    visit_stmt(s, &mut |l: LocalId, _: Access| hit |= ls.contains(&l));
    hit
}

/// Where in `stmts[..at]` a statement touching neither of `ls` can go up to: just past the
/// last that touches one.
fn reach(stmts: &[Stmt], at: usize, ls: [LocalId; 2]) -> usize {
    stmts[..at]
        .iter()
        .rposition(|s| touches(s, ls))
        .map_or(0, |k| k + 1)
}

/// Each move a block ends with goes up to where its value is ready: past every statement that
/// does not access either local, and into the one predecessor that only jumps here. Neither
/// local is reachable through a pointer, so no call between sees the move; a statement that may
/// unwind ends its block in a branch, so none is crossed.
fn hoist_moves(f: &mut MirFn) {
    let private = private(f);
    let mut preds = vec![0u32; f.blocks.len()];
    for b in &f.blocks {
        for s in successors(&b.term) {
            preds[s.0 as usize] += 1;
        }
    }
    // Per block, the predecessor that only jumps to it, when it has one predecessor.
    let mut only_from: Vec<Option<usize>> = vec![None; f.blocks.len()];
    for (i, b) in f.blocks.iter().enumerate() {
        if let Terminator::Goto(t) = b.term
            && preds[t.0 as usize] == 1
            && t.0 as usize != i
        {
            only_from[t.0 as usize] = Some(i);
        }
    }
    for start in 0..f.blocks.len() {
        // The block's trailing moves, taken out last first.
        let mut moves = Vec::new();
        while let Some(s) = f.blocks[start]
            .stmts
            .pop_if(|s| as_move(s, &private).is_some())
        {
            moves.push(s);
        }
        // Each goes back first first, so a later move stays below an earlier one it reads.
        for mv in moves.into_iter().rev() {
            let ls = as_move(&mv, &private).expect("a move taken out as one");
            let mut b = start;
            let mut at = reach(&f.blocks[b].stmts, f.blocks[b].stmts.len(), ls);
            // A chain of blocks with one predecessor each is acyclic once unreached blocks are
            // gone, so it ends within as many steps as there are blocks.
            for _ in 0..only_from.len() {
                let Some(p) = only_from[b].filter(|&p| at == 0 && p != start) else {
                    break;
                };
                b = p;
                at = reach(&f.blocks[b].stmts, f.blocks[b].stmts.len(), ls);
            }
            f.blocks[b].stmts.insert(at, mv);
        }
    }
}

/// Shares the code of `f`'s blocks, to a fixpoint: blocks that run the same statements into the
/// same successors merge, and two blocks that end alike before the same terminator give up
/// that tail to one block both jump to (a `?` exit's first `destroy` shares the tail of a later
/// exit's ladder). Each round merges or splits a block, or ends the walk.
fn merge_blocks(f: &mut MirFn) {
    for _ in 0..=f.blocks.len() {
        if !(merge_equal(f) | split_tails(f)) {
            break;
        }
    }
}

/// A statement or terminator as the merge compares it: the derived `Debug` text of a copy with
/// each local and block set to 0, which states every other field, and the locals the copy's
/// fields held, in `stmt_locals_mut`'s order.
#[derive(PartialEq, Eq, Hash)]
struct Shape {
    text: String,
    locals: Vec<u32>,
}

fn stmt_shape(s: &Stmt) -> Shape {
    let mut s = s.clone();
    let mut locals = Vec::new();
    stmt_locals_mut(&mut s, &mut |l| {
        locals.push(std::mem::replace(l, LocalId(0)).0)
    });
    Shape {
        text: format!("{s:?}"),
        locals,
    }
}

fn term_shape(t: &Terminator) -> Shape {
    let mut t = t.clone();
    let mut locals = Vec::new();
    term_locals_mut(&mut t, &mut |l| {
        locals.push(std::mem::replace(l, LocalId(0)).0)
    });
    targets_mut(&mut t, |b| *b = BlockId(0));
    Shape {
        text: format!("{t:?}"),
        locals,
    }
}

/// A block as the merge compares it: each statement's shape but source positions', with its
/// index in the block, and its terminator's.
struct Body {
    stmts: Vec<(usize, Shape)>,
    term: Shape,
}

fn bodies(f: &MirFn) -> Vec<Body> {
    (f.blocks.iter())
        .map(|b| Body {
            stmts: (b.stmts.iter().enumerate())
                .filter(|(_, s)| !matches!(s, Stmt::Loc(_)))
                .map(|(i, s)| (i, stmt_shape(s)))
                .collect(),
            term: term_shape(&b.term),
        })
        .collect()
}

/// Merges the blocks that run the same statements on the same locals into the same successors,
/// then drops the copies; whether any merged (merging two blocks can make their predecessors
/// the same, which the next round merges). Two blocks agree up to renaming their temporaries
/// (`block_temps`), each named by its first appearance. Source positions are not compared, so
/// a merged block keeps the first copy's.
fn merge_equal(f: &mut MirFn) -> bool {
    let temps = block_temps(f);
    let mut ids: HashMap<String, u32> = HashMap::new();
    let keys: Vec<u32> = (bodies(f).into_iter().enumerate())
        .map(|(bi, body)| {
            let mut renamed: HashMap<u32, usize> = HashMap::new();
            let mut key = String::new();
            for sh in body.stmts.iter().map(|(_, s)| s).chain([&body.term]) {
                key.push_str(&sh.text);
                for &l in &sh.locals {
                    if temps[l as usize] == Some(bi as u32) {
                        let k = renamed.len();
                        let _ = write!(key, " t{}", renamed.entry(l).or_insert(k));
                    } else {
                        let _ = write!(key, " l{l}");
                    }
                }
                key.push('\n');
            }
            let next = ids.len() as u32;
            *ids.entry(key).or_insert(next)
        })
        .collect();
    let mut into: Vec<Option<BlockId>> = vec![None; f.blocks.len()];
    let mut seen: HashMap<(u32, Vec<BlockId>), BlockId> = HashMap::new();
    for (b, block) in f.blocks.iter().enumerate() {
        match seen.entry((keys[b], successors(&block.term))) {
            Entry::Occupied(e) => into[b] = Some(*e.get()),
            Entry::Vacant(e) => {
                e.insert(BlockId(b as u32));
            }
        }
    }
    for b in &mut f.blocks {
        targets_mut(&mut b.term, |t| *t = into[t.0 as usize].unwrap_or(*t));
    }
    remove_unreached(f);
    into.iter().any(Option::is_some)
}

/// For each two blocks with the same terminator into the same successors whose statements end
/// alike (`common_tail`), a block runs that tail once and both jump to it: the one that is all
/// tail serves as it, else a new block holds the second's. A block takes part in one split a
/// call; whether any did.
fn split_tails(f: &mut MirFn) -> bool {
    let temps = block_temps(f);
    let bodies = bodies(f);
    // The blocks by terminator and successors, in block order, so the IR is reproducible.
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut group_of: HashMap<(&Shape, Vec<BlockId>), usize> = HashMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let g = *group_of
            .entry((&bodies[bi].term, successors(&b.term)))
            .or_insert_with(|| {
                groups.push(Vec::new());
                groups.len() - 1
            });
        groups[g].push(bi);
    }
    let mut plan = Vec::new();
    for mut free in groups {
        while let Some(a) = free.pop() {
            let found = (free.iter().enumerate()).find_map(|(k, &b)| {
                let n = common_tail([(a, &bodies[a]), (b, &bodies[b])], &temps);
                (n > 0).then_some((k, b, n))
            });
            if let Some((k, b, n)) = found {
                free.swap_remove(k);
                plan.push((a, b, n));
            }
        }
    }
    for &(a, b, n) in &plan {
        // Where block `x`'s tail of `n` statements starts.
        let at = |x: usize| {
            let (i, _) = (bodies[x].stmts.iter().rev().take(n).next_back()).expect("a tail");
            *i
        };
        let whole = |x: usize| bodies[x].stmts.len() == n;
        let (keep, give) = match (whole(a), whole(b)) {
            (_, true) => (b, a),
            (true, false) => (a, b),
            (false, false) => {
                let tail = f.blocks[b].stmts.split_off(at(b));
                let s = BlockId(u32::try_from(f.blocks.len()).expect("block count"));
                let term = std::mem::replace(&mut f.blocks[b].term, Terminator::Goto(s));
                f.blocks.push(BasicBlock { stmts: tail, term });
                (s.0 as usize, a)
            }
        };
        f.blocks[give].stmts.truncate(at(give));
        f.blocks[give].term = Terminator::Goto(BlockId(keep as u32));
    }
    !plan.is_empty()
}

/// How many statements blocks `a` and `b` end alike with: equal shapes on the same locals, but
/// for temporaries of each, which pair one to one and which the statements before the tail do
/// not name.
fn common_tail([(a, sa), (b, sb)]: [(usize, &Body); 2], temps: &[Option<u32>]) -> usize {
    let (sa, sb) = (&sa.stmts, &sb.stmts);
    let longest = (1..=sa.len().min(sb.len()))
        .take_while(|&n| pairing(sa, sb, n, [a, b], temps).is_some())
        .last()
        .unwrap_or(0);
    // A statement before the tail naming a renamed temporary would hand it a value the tail's
    // copy never sees.
    let named_before = |s: &[(usize, Shape)], n: usize, l: u32| {
        (s.iter().rev().skip(n)).any(|(_, sh)| sh.locals.contains(&l))
    };
    (1..=longest)
        .rev()
        .find(|&n| {
            pairing(sa, sb, n, [a, b], temps).is_some_and(|pairs| {
                (pairs.into_iter().filter(|(x, y)| x != y)).all(|(x, y)| {
                    (named_before(sa, n, x), named_before(sb, n, y)) == (false, false)
                })
            })
        })
        .unwrap_or(0)
}

/// The pairing of locals that makes the last `n` statements of `sa` and `sb` alike, if one
/// does: equal locals, or a temporary of block `a` with one of block `b`, one to one.
fn pairing(
    sa: &[(usize, Shape)],
    sb: &[(usize, Shape)],
    n: usize,
    [a, b]: [usize; 2],
    temps: &[Option<u32>],
) -> Option<Vec<(u32, u32)>> {
    let mut ab: HashMap<u32, u32> = HashMap::new();
    let mut ba: HashMap<u32, u32> = HashMap::new();
    for ((_, x), (_, y)) in sa.iter().rev().zip(sb.iter().rev()).take(n) {
        if (&x.text, x.locals.len()) != (&y.text, y.locals.len()) {
            return None;
        }
        for (&p, &q) in x.locals.iter().zip(&y.locals) {
            let fresh = p == q
                || (temps[p as usize], temps[q as usize]) == (Some(a as u32), Some(b as u32));
            let to = *ab.entry(p).or_insert(q);
            let from = *ba.entry(q).or_insert(p);
            if (fresh, to, from) != (true, q, p) {
                return None;
            }
        }
    }
    Some(ab.into_iter().collect())
}
