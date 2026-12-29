//! What an optimised build makes of loops before clang sees them, which LLVM would have to know
//! more of the program to do.
//!
//! **A pull that skips is no loop of its own** (`merge`). `Filter::next` pulls until an item
//! passes, so inlined into the loop that consumes it (`count`, `fold`, a `for`) it is a loop in a
//! loop, whose inner one is left at every item that passes: nothing is vectorised and each item
//! that passes is a branch the processor guesses. LLVM keeps the nest, and makes it again of one
//! header with two ways back. Here such a function is inlined first, and its way back taken by
//! way of the consuming loop's: one loop, an item each time round, whatever was skipped. What
//! stands before the function's own loop is run again then, so the loop may change none of it.
//!
//! **A count of what a loop does stays within the loop's bound** (`count`). `n += 1`, at most once
//! for each step of a counter that starts at 0 and is tested against a length, does not overflow
//! where that length's type holds no more than `n`'s; the test of it goes, and with it what kept
//! the loop from being vectorised.

use std::collections::HashMap;

use crate::native::mir::{
    BasicBlock, BlockId, Callee, FnRoles, FnShape, Inline, Layouts, LocalId, MirFn, MirTy, Operand,
    OverflowOp, Pass, Place, PlaceElem, RetShape, Rvalue, Stmt, Terminator,
};
use crate::native::visit::{
    Access, remove_unreached, stmt_locals_mut, successors, targets_mut, term_locals_mut,
    visit_stmt, visit_term,
};
use crate::syntax::{BinOp, IntTy};

/// How many blocks lead from a loop's head to the call it starts with.
const LEAD: usize = 8;

/// Inlines each function that is a loop from its start into the loops that start by calling it,
/// as one loop, callees first.
pub fn merge(fns: &mut [MirFn], layouts: &Layouts) {
    let index = index(fns);
    // Callees first.
    let mut order = Vec::with_capacity(fns.len());
    let mut seen = vec![false; fns.len()];
    for root in 0..fns.len() {
        let mut stack = vec![(root, false)];
        while let Some((i, done)) = stack.pop() {
            if done {
                order.push(i);
            } else if !std::mem::replace(&mut seen[i], true) {
                stack.push((i, true));
                stack.extend(
                    (fns[i].blocks.iter().flat_map(|b| &b.stmts))
                        .filter_map(|s| callee(s, &index))
                        .filter(|&j| !seen[j])
                        .map(|j| (j, false)),
                );
            }
        }
    }
    // Per function, where its loop starts, for one that may be merged into a caller's.
    let mut head: Vec<Option<BlockId>> = vec![None; fns.len()];
    let mut done = vec![false; fns.len()];
    for i in order {
        while let Some((site, j)) = site(&fns[i], i, &index, &head) {
            let g = fns[j].clone();
            inline(&mut fns[i], &g, head[j].expect("a loop"), &site, layouts);
        }
        // One that may come to be inlined into itself is not: a caller would never be done with it.
        let again = (fns[i].blocks.iter().flat_map(|b| &b.stmts))
            .filter_map(|s| callee(s, &index))
            .any(|j| !done[j] && fns[j].inline == Inline::Always);
        done[i] = true;
        if !again {
            head[i] = skips(&fns[i]);
        }
    }
}

fn callee(s: &Stmt, index: &HashMap<String, usize>) -> Option<usize> {
    match s {
        Stmt::Call {
            callee: Callee::Fn(sym),
            ..
        } => index.get(sym.as_str()).copied(),
        _ => None,
    }
}

/// The head of the loop `f` is from its start, if LLVM would inline it everywhere: going on from
/// the head is then the same as calling it again.
fn skips(f: &MirFn) -> Option<BlockId> {
    let apart = [
        FnRoles::FORCED,
        FnRoles::TASK,
        FnRoles::PAR_BRANCH,
        FnRoles::FOREIGN,
        FnRoles::EXPORT,
    ];
    if f.inline != Inline::Always
        || f.shape == FnShape::WithBody
        || f.step.is_some()
        || apart.iter().any(|&r| f.roles.has(r))
    {
        return None;
    }
    let lead = Lead::new(f);
    let mut at = BlockId(0);
    let mut writes = Vec::new();
    let mut led = Vec::new();
    for _ in 0..LEAD {
        if cycles(f, at) {
            return stands(f, &lead, &led, &writes).then_some(at);
        }
        led.push(at);
        let b = &f.blocks[at.0 as usize];
        if !b.stmts.iter().all(|s| lead.repeats(s, &mut writes)) {
            return None;
        }
        let Terminator::Goto(next) = b.term else {
            return None;
        };
        at = next;
    }
    None
}

/// Whether what a call of `f` sets before its loop, by the blocks `led`, the loop leaves as it is: its
/// parameters, and the locals `seen` says are written there. A way back that goes by the start of
/// the loop around the call sets them again.
fn stands(f: &MirFn, lead: &Lead, led: &[BlockId], seen: &[(LocalId, bool)]) -> bool {
    let mut set = vec![false; f.locals.len()];
    for p in &f.params {
        set[p.local.0 as usize] = true;
    }
    for &(l, written) in seen {
        set[l.0 as usize] |= written;
    }
    if set.iter().zip(&lead.lent).any(|(&s, &lent)| s && lent) {
        return false;
    }
    (f.blocks.iter().enumerate())
        .filter(|(b, _)| !led.contains(&BlockId(*b as u32)))
        .flat_map(|(_, b)| &b.stmts)
        .all(|s| {
            let mut ok = true;
            // A part of a struct that is written is reported as read: only an assignment says
            // which of the two it is.
            let copy = matches!(s, Stmt::Assign(..));
            let reached = addresses_through(s);
            visit_stmt(s, &mut |l: LocalId, a: Access| {
                let part = !copy && matches!(f.locals[l.0 as usize], MirTy::Struct(_));
                let read = a == Access::Use || a == Access::Addr && reached;
                ok &= !set[l.0 as usize] || read && !part;
            });
            if let Stmt::Assign(dst, _) = s {
                let through = matches!(dst.proj.first(), Some(PlaceElem::Deref(_)));
                ok &= through || !set[dst.local.0 as usize];
            }
            ok
        })
}

/// Whether `f` comes back to `at`.
fn cycles(f: &MirFn, at: BlockId) -> bool {
    reached(f, at)
        .iter()
        .zip(&f.blocks)
        .any(|(&r, b)| r && successors(&b.term).contains(&at))
}

/// Per block of `f`, whether it is reached from `at`, which is.
fn reached(f: &MirFn, at: BlockId) -> Vec<bool> {
    let mut r = vec![false; f.blocks.len()];
    let mut stack = vec![at];
    while let Some(b) = stack.pop() {
        if !std::mem::replace(&mut r[b.0 as usize], true) {
            stack.extend(successors(&f.blocks[b.0 as usize].term));
        }
    }
    r
}

/// The code before a call that may be run again to the same end: it writes only locals no pointer
/// is taken to, from others of them that it does not write, and reads no memory.
struct Lead {
    lent: Vec<bool>,
}

impl Lead {
    fn new(f: &MirFn) -> Self {
        Lead { lent: lent(f) }
    }

    /// Whether `s` is such code, `read` holding what the statements before it read of what they
    /// had not written, and wrote.
    fn repeats(&self, s: &Stmt, seen: &mut Vec<(LocalId, bool)>) -> bool {
        let (dst, rv) = match s {
            Stmt::Loc(_) => return true,
            Stmt::Assign(dst, rv) => (dst, rv),
            _ => return false,
        };
        let direct = |p: &Place| !p.proj.iter().any(|e| matches!(e, PlaceElem::Deref(_)));
        let plain = |o: &Operand| match o {
            Operand::Place(p) => direct(p),
            Operand::Addr(_) => false,
            _ => true,
        };
        let pure = match rv {
            Rvalue::Use(o) => plain(o),
            // The address of a part of what a local points to.
            Rvalue::AddrOf(p) => {
                p.proj.is_empty() || !p.proj[1..].iter().any(|e| matches!(e, PlaceElem::Deref(_)))
            }
            Rvalue::ZeroInit(_) => true,
            Rvalue::Aggregate(os) => os.iter().all(plain),
            _ => false,
        };
        // A part written is reported as a read of the local, so a read of the part before it would
        // go unseen: the second time it would read what this writes.
        if !pure || !dst.proj.is_empty() || self.lent[dst.local.0 as usize] {
            return false;
        }
        let mut ok = true;
        visit_stmt(s, &mut |l: LocalId, a: Access| match a {
            // The address of a local is one, whatever it holds; that of what one points to
            // reads it.
            Access::Addr => {
                if let Rvalue::AddrOf(p) = rv
                    && !p.proj.is_empty()
                {
                    ok &= !self.lent[l.0 as usize] || direct(p);
                    if !direct(p) && !seen.contains(&(l, true)) {
                        seen.push((l, false));
                    }
                }
            }
            Access::Use => {
                ok &= !self.lent[l.0 as usize];
                if !seen.contains(&(l, true)) {
                    seen.push((l, false));
                }
            }
            Access::Def => {
                ok &= !seen.contains(&(l, false));
                seen.push((l, true));
            }
            Access::Lend => ok = false,
        });
        ok
    }
}

/// Whether `s` takes an address by way of a local's pointer, which is not the local's own.
fn addresses_through(s: &Stmt) -> bool {
    matches!(s, Stmt::Assign(_, Rvalue::AddrOf(p))
        if matches!(p.proj.first(), Some(PlaceElem::Deref(_))))
}

/// Per local of `f`, whether a pointer to it is taken or lent.
fn lent(f: &MirFn) -> Vec<bool> {
    let mut lent = vec![false; f.locals.len()];
    let mut note = |l: LocalId, a: Access| {
        if matches!(a, Access::Addr | Access::Lend) {
            lent[l.0 as usize] = true;
        }
    };
    for b in &f.blocks {
        for s in &b.stmts {
            if addresses_through(s) {
                continue;
            }
            visit_stmt(s, &mut note);
        }
        visit_term(&b.term, &mut note);
    }
    lent
}

/// A call to be inlined.
struct Site {
    block: usize,
    stmt: usize,
    /// The head of the loop the call is what comes first in, or of none, at the start of a
    /// function that then is a loop from its own.
    head: Option<BlockId>,
}

/// A call in `fns[i]` of a function that is a loop from its start, by a loop's start or by its own.
fn site(
    f: &MirFn,
    i: usize,
    index: &HashMap<String, usize>,
    head: &[Option<BlockId>],
) -> Option<(Site, usize)> {
    let calls = |s: &Stmt| callee(s, index).filter(|&j| j != i && head[j].is_some());
    if !f
        .blocks
        .iter()
        .any(|b| b.stmts.iter().any(|s| calls(s).is_some()))
    {
        return None;
    }
    let lead = Lead::new(f);
    let first = |from: BlockId| {
        let (mut at, mut seen) = (from, Vec::new());
        for _ in 0..LEAD {
            let b = &f.blocks[at.0 as usize];
            for (k, s) in b.stmts.iter().enumerate() {
                if let Some(j) = calls(s) {
                    return Some((at.0 as usize, k, j));
                }
                if !lead.repeats(s, &mut seen) {
                    return None;
                }
            }
            let Terminator::Goto(next) = b.term else {
                return None;
            };
            at = next;
        }
        None
    };
    (0..f.blocks.len())
        .map(|b| (BlockId(b as u32), true))
        .chain((f.inline == Inline::Always && f.step.is_none()).then_some((BlockId(0), false)))
        .find_map(|(b, looped)| {
            let (block, stmt, j) = first(b)?;
            let head = looped.then_some(b);
            (!looped || cycles(f, b)).then_some((Site { block, stmt, head }, j))
        })
}

/// Puts the code of `g` in the place of the call at `site`; its loop's way back to `head` goes by
/// the way back of `f`'s loop.
fn inline(f: &mut MirFn, g: &MirFn, head: BlockId, site: &Site, layouts: &Layouts) {
    let locals = f.locals.len() as u32;
    f.locals.extend_from_slice(&g.locals);
    if let Some(step) = &mut f.step {
        step.field_of.resize(f.locals.len(), None);
    }
    let copy = f.blocks.len() as u32;
    let b = &mut f.blocks[site.block];
    let mut rest = b.stmts.split_off(site.stmt);
    let after = rest.split_off(1);
    let Some(Stmt::Call { dst, ret, args, .. }) = rest.pop() else {
        unreachable!("a site is a call");
    };
    // What is inlined is at the call's place: its own is in another function.
    let loc = b
        .stmts
        .iter()
        .rev()
        .find(|s| matches!(s, Stmt::Loc(_)))
        .cloned();
    for (p, a) in g.params.iter().zip(args) {
        let l = LocalId(p.local.0 + locals);
        let ty = g.locals[p.local.0 as usize];
        b.stmts
            .push(Stmt::Assign(Place::local(l, ty), Rvalue::Use(a)));
    }
    let term = std::mem::replace(&mut b.term, Terminator::Goto(BlockId(copy)));
    let cont = BlockId(copy + g.blocks.len() as u32);
    let latch = BlockId(cont.0 + 1);
    let around = reached(g, head);
    for (b, around) in g.blocks.iter().zip(around) {
        let mut stmts: Vec<Stmt> = loc.iter().cloned().collect();
        stmts.extend(
            b.stmts
                .iter()
                .filter(|s| !matches!(s, Stmt::Loc(_)))
                .cloned(),
        );
        let mut term = b.term.clone();
        let shift = &mut |l: &mut LocalId| l.0 += locals;
        for s in &mut stmts {
            stmt_locals_mut(s, shift);
        }
        term_locals_mut(&mut term, shift);
        if let Terminator::Return { unw, val, .. } = term {
            match val {
                Some(v) => stmts.push(Stmt::Assign(dst.clone(), Rvalue::Use(v))),
                None if layouts.pass(dst.ty) != Pass::Mem => {
                    stmts.push(Stmt::Assign(dst.clone(), Rvalue::ZeroInit(dst.ty)));
                }
                None => {}
            }
            if let RetShape::Fallible { unw: to } = ret {
                stmts.push(Stmt::Assign(
                    Place::local(to, MirTy::Ptr),
                    Rvalue::Use(unw.unwrap_or(Operand::NullPtr)),
                ));
            }
            term = Terminator::Goto(cont);
        } else {
            targets_mut(&mut term, |b| {
                *b = if around && *b == head && site.head.is_some() {
                    latch
                } else {
                    BlockId(b.0 + copy)
                };
            });
        }
        f.blocks.push(BasicBlock { stmts, term });
    }
    f.blocks.push(BasicBlock {
        stmts: loc.into_iter().chain(after).collect(),
        term,
    });
    if let Some(to) = site.head {
        // Every way back is one, so that LLVM finds one loop and not two with one head.
        f.blocks.push(BasicBlock {
            stmts: Vec::new(),
            term: Terminator::Goto(to),
        });
        let around = reached(f, to);
        for (b, around) in f.blocks[..latch.0 as usize].iter_mut().zip(around) {
            targets_mut(&mut b.term, |b| {
                if around && *b == to {
                    *b = latch;
                }
            });
        }
    }
    remove_unreached(f);
}

/// Takes the test of each `n += 1` that a loop's own bound keeps from overflowing.
pub fn count(fns: &mut [MirFn], layouts: &Layouts) {
    let index = index(fns);
    let free: Vec<Vec<Sum>> = fns
        .iter()
        .map(|f| {
            bounded(
                f,
                &Elems {
                    fns,
                    index: &index,
                    layouts,
                },
            )
        })
        .collect();
    for (f, free) in fns.iter_mut().zip(free) {
        for s in free.into_iter().rev() {
            uncheck(f, s);
        }
    }
}

fn index(fns: &[MirFn]) -> HashMap<String, usize> {
    (fns.iter().enumerate())
        .map(|(i, f)| (f.name.clone(), i))
        .collect()
}

/// What tells the elements of a view that take no room.
struct Elems<'a> {
    fns: &'a [MirFn],
    index: &'a HashMap<String, usize>,
    layouts: &'a Layouts,
}

impl Elems<'_> {
    /// Whether block `b` takes an element that takes room out of view `v`: std's indexing of it
    /// steps by the element's type.
    fn sized(&self, b: &BasicBlock, v: LocalId) -> bool {
        b.stmts.iter().any(|s| {
            let Stmt::Call { args, .. } = s else {
                return false;
            };
            let of = |a: &Operand| matches!(a, Operand::Place(p) if p.local == v);
            args.iter().any(of)
                && callee(s, self.index).is_some_and(|g| {
                    self.fns[g].name.starts_with("w.fn_index_ref") && self.steps(g, 2)
                })
        })
    }

    fn steps(&self, g: usize, deep: usize) -> bool {
        self.fns[g]
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|s| match s {
                Stmt::Assign(_, Rvalue::PtrIndex { ty, .. }) => self.layouts.type_layout(*ty).0 > 0,
                _ => deep > 0 && callee(s, self.index).is_some_and(|g| self.steps(g, deep - 1)),
            })
    }
}

/// A checked `n + 1` that becomes `n`.
#[derive(Clone, Copy)]
struct Sum {
    n: LocalId,
    ty: IntTy,
    block: usize,
    stmt: usize,
}

/// The integer type `ty` is.
fn int(ty: MirTy) -> Option<IntTy> {
    match ty {
        MirTy::Int => Some(IntTy::I64),
        MirTy::Fixed(it) => Some(it),
        _ => None,
    }
}

fn constant(o: &Operand) -> Option<i128> {
    match o {
        Operand::Int(n) => Some(i128::from(*n)),
        Operand::Fixed(_, n) => Some(*n),
        _ => None,
    }
}

fn whole(p: &Place) -> Option<LocalId> {
    p.proj.is_empty().then_some(p.local)
}

/// The local `o` reads before statement `at` of `b`, through the copies the block makes.
fn copied(b: &BasicBlock, at: usize, o: &Operand) -> Option<LocalId> {
    let Operand::Place(p) = o else { return None };
    let l = whole(p)?;
    for s in b.stmts[..at].iter().rev() {
        let mut written = false;
        visit_stmt(s, &mut |x: LocalId, a: Access| {
            written |= x == l && a == Access::Def
        });
        if written {
            return match s {
                Stmt::Assign(_, Rvalue::Use(Operand::Place(p))) => whole(p),
                _ => None,
            };
        }
    }
    Some(l)
}

fn sums(f: &MirFn) -> Vec<Sum> {
    let mut found = Vec::new();
    for (block, b) in f.blocks.iter().enumerate() {
        for (stmt, s) in b.stmts.iter().enumerate() {
            let Stmt::OverflowArith {
                op: OverflowOp::Add,
                it,
                lhs,
                rhs,
                val_dst,
                ..
            } = s
            else {
                continue;
            };
            let (Some(1), Some(n), Some(v), Terminator::Branch { else_bb, .. }) =
                (constant(rhs), copied(b, stmt, lhs), whole(val_dst), &b.term)
            else {
                continue;
            };
            // Nothing between reads or writes `n` but the store of the sum.
            let next = &f.blocks[else_bb.0 as usize];
            let stored = first(next).is_some_and(|k| {
                matches!(&next.stmts[k], Stmt::Assign(d, Rvalue::Use(Operand::Place(p)))
                        if whole(d) == Some(n) && whole(p) == Some(v))
            });
            if stored {
                found.push(Sum {
                    n,
                    ty: *it,
                    block,
                    stmt,
                });
            }
        }
    }
    found
}

/// A loop's counter: a local that starts at a constant and goes up by one where it was tested to
/// be below something.
struct Counter {
    /// The most it is, by its type or by what it is tested against.
    most: i128,
    /// The block that follows where it was tested to be below that, the blocks that step it, and
    /// those that start it.
    under: usize,
    steps: Vec<usize>,
    starts: Vec<usize>,
}

impl Counter {
    /// Whether what is added to in the blocks `adds` and set to 0 in `zeros` is never more than
    /// `most`: the count is at most the steps made since it was 0.
    fn holds(&self, f: &MirFn, most: i128, adds: &[usize], zeros: &[usize]) -> bool {
        let past = |from: &[usize], entry: bool, stop: &[&[usize]]| {
            let mut out = vec![false; f.blocks.len()];
            for &b in stop.iter().copied().flatten() {
                out[b] = true;
            }
            if entry {
                beyond_entry(f, &out)
            } else {
                beyond(f, from, &out)
            }
        };
        let none = |reached: &[bool], of: &[usize]| !of.iter().any(|&b| reached[b]);
        let (starts, steps) = (&self.starts[..], &self.steps[..]);
        // It steps where it is tested alone, so it does not wrap.
        let moved = [starts, steps].concat();
        let untested = past(&moved, false, &[&[self.under]]);
        let entered = past(&[], true, &[&[self.under]]);
        // From one sum to the next there is a step, or the count starts anew; and the counter
        // does so where the count does.
        if self.most > most
            || !none(&untested, steps)
            || !none(&entered, steps)
            || !none(&past(adds, false, &[zeros, steps]), adds)
            || !none(&past(adds, false, &[zeros]), starts)
            || adds.iter().any(|b| starts.contains(b) || steps.contains(b))
        {
            return false;
        }
        // The first is where the counter is below what it is tested against, or past a step made
        // since both started, whichever did last.
        none(&untested, adds) && none(&entered, adds)
            || none(&past(starts, false, &[zeros, steps]), adds)
                && none(&past(zeros, false, &[steps]), adds)
                && none(&past(&[], true, &[zeros, steps]), adds)
    }
}

/// Whether `l` has a value from outside the function.
fn param(f: &MirFn, l: LocalId) -> bool {
    f.cancel == Some(l) || f.params.iter().any(|p| p.local == l)
}

/// The place of the first statement of `b` that does something.
fn first(b: &BasicBlock) -> Option<usize> {
    b.stmts.iter().position(|s| !matches!(s, Stmt::Loc(_)))
}

fn most(ty: IntTy) -> i128 {
    let bits = ty.bits() - u32::from(ty.signed());
    (1i128 << bits) - 1
}

/// The blocks that write local `l` whole, with what they write, unless it is written otherwise.
fn writes(f: &MirFn, l: LocalId) -> Option<Vec<(usize, usize)>> {
    let mut at = Vec::new();
    for (b, bb) in f.blocks.iter().enumerate() {
        for (k, s) in bb.stmts.iter().enumerate() {
            let mut hit = false;
            visit_stmt(s, &mut |x: LocalId, a: Access| {
                hit |= x == l && a == Access::Def
            });
            if hit {
                if !matches!(s, Stmt::Assign(..)) {
                    return None;
                }
                at.push((b, k));
            }
        }
    }
    Some(at)
}

fn counters(f: &MirFn, lent: &[bool], elems: &Elems) -> Vec<Counter> {
    let mut preds = vec![0usize; f.blocks.len()];
    for b in &f.blocks {
        for s in successors(&b.term) {
            preds[s.0 as usize] += 1;
        }
    }
    let mut found = Vec::new();
    for b in &f.blocks {
        // `c = i < len; if c`.
        let Terminator::Branch {
            cond: Operand::Place(c),
            then_bb,
            ..
        } = &b.term
        else {
            continue;
        };
        let Some(Stmt::Assign(d, Rvalue::Binary(BinOp::Lt, Operand::Place(i), len))) =
            b.stmts.iter().rfind(|s| !matches!(s, Stmt::Loc(_)))
        else {
            continue;
        };
        let (Some(i), Some(ty)) = (whole(i), int(i.ty)) else {
            continue;
        };
        let under = then_bb.0 as usize;
        if d != c || whole(d).is_none() || lent[i.0 as usize] || preds[under] != 1 || param(f, i) {
            continue;
        }
        let Some(at) = writes(f, i) else { continue };
        let (mut steps, mut starts, mut ok) = (Vec::new(), Vec::new(), true);
        for (block, k) in at {
            let Stmt::Assign(_, rv) = &f.blocks[block].stmts[k] else {
                unreachable!("`writes` answers assignments");
            };
            match rv {
                Rvalue::Use(o) if !ty.signed() || constant(o).is_some_and(|n| n >= 0) => {
                    starts.push(block);
                }
                Rvalue::Binary(BinOp::WrapAdd, x, one)
                | Rvalue::Proved(OverflowOp::Add, x, one)
                    // Two in a block would follow one test.
                    if constant(one) == Some(1)
                        && copied(&f.blocks[block], k, x) == Some(i)
                        && !steps.contains(&block) =>
                {
                    steps.push(block);
                }
                _ => ok = false,
            }
        }
        if ok && !steps.is_empty() && !steps.iter().any(|b| starts.contains(b)) {
            let most = if view_of(f, lent, len, elems.layouts)
                .is_some_and(|v| elems.sized(&f.blocks[under], v))
            {
                most(IntTy::I64)
            } else {
                most(ty)
            };
            found.push(Counter {
                most,
                under,
                steps,
                starts,
            });
        }
    }
    found
}

/// The view `o` is the length of. One of elements that take room is no longer than an address can
/// go, half of what a `usize` holds.
fn view_of(f: &MirFn, lent: &[bool], o: &Operand, layouts: &Layouts) -> Option<LocalId> {
    let mut o = o;
    for _ in 0..4 {
        let Operand::Place(p) = o else { return None };
        if let [PlaceElem::Field(1, _)] = p.proj[..] {
            let of = f.locals[p.local.0 as usize];
            return (layouts.pass(of) == Pass::Pair).then_some(p.local);
        }
        let l = whole(p).filter(|l| !lent[l.0 as usize])?;
        let mut at = writes(f, l)?.into_iter();
        let (Some((b, k)), None) = (at.next(), at.next()) else {
            return None;
        };
        let Stmt::Assign(_, Rvalue::Use(from)) = &f.blocks[b].stmts[k] else {
            return None;
        };
        o = from;
    }
    None
}

/// The sums of `f` that cannot overflow, in order.
fn bounded(f: &MirFn, elems: &Elems) -> Vec<Sum> {
    let sums = sums(f);
    if sums.is_empty() || f.step.is_some() {
        return Vec::new();
    }
    let lent = lent(f);
    let counters = counters(f, &lent, elems);
    let mut free = Vec::new();
    for s in &sums {
        if lent[s.n.0 as usize] || param(f, s.n) {
            continue;
        }
        // Each write of it is a start at 0 or the store of one of its sums.
        let Some(at) = writes(f, s.n) else { continue };
        let mine: Vec<Sum> = sums.iter().filter(|o| o.n == s.n).copied().collect();
        let stores: Vec<usize> = (mine.iter())
            .filter_map(|o| match f.blocks[o.block].term {
                Terminator::Branch { else_bb, .. } => Some(else_bb.0 as usize),
                _ => None,
            })
            .collect();
        let mut zeros = Vec::new();
        let mut ok = true;
        for (b, k) in at {
            match &f.blocks[b].stmts[k] {
                Stmt::Assign(_, Rvalue::Use(o)) if constant(o) == Some(0) => zeros.push(b),
                _ => ok &= stores.contains(&b) && Some(k) == first(&f.blocks[b]),
            }
        }
        let adds: Vec<usize> = mine.iter().map(|o| o.block).collect();
        // One store may follow one sum alone, and a block that starts it adds nothing.
        ok &= stores.iter().all(|b| {
            (f.blocks.iter())
                .filter(|x| successors(&x.term).contains(&BlockId(*b as u32)))
                .count()
                == 1
        });
        ok &= !zeros.iter().any(|z| adds.contains(z) || stores.contains(z));
        if ok
            && counters
                .iter()
                .any(|c| c.holds(f, most(s.ty), &adds, &zeros))
        {
            free.push(*s);
        }
    }
    free
}

/// Makes the checked `s` one that cannot overflow, and its test false.
fn uncheck(f: &mut MirFn, s: Sum) {
    let stmts = &mut f.blocks[s.block].stmts;
    let Stmt::OverflowArith {
        lhs,
        rhs,
        val_dst,
        ovf_dst,
        ..
    } = stmts[s.stmt].clone()
    else {
        unreachable!("a sum is one");
    };
    stmts[s.stmt] = Stmt::Assign(val_dst, Rvalue::Proved(OverflowOp::Add, lhs, rhs));
    let never = Rvalue::Use(Operand::Bool(false));
    stmts.insert(s.stmt + 1, Stmt::Assign(ovf_dst, never));
}

/// Per block of `f`, whether it is reached past the end of one of `from` by blocks `stop` does not
/// hold; those it holds are not gone into.
fn beyond(f: &MirFn, from: &[usize], stop: &[bool]) -> Vec<bool> {
    let mut r = vec![false; f.blocks.len()];
    let mut stack: Vec<usize> = from.to_vec();
    while let Some(b) = stack.pop() {
        for s in successors(&f.blocks[b].term) {
            let s = s.0 as usize;
            if !stop[s] && !std::mem::replace(&mut r[s], true) {
                stack.push(s);
            }
        }
    }
    r
}

/// The same from the function's entry, which is one of them unless `stop` holds it.
fn beyond_entry(f: &MirFn, stop: &[bool]) -> Vec<bool> {
    if stop[0] {
        return vec![false; f.blocks.len()];
    }
    let mut r = beyond(f, &[0], stop);
    r[0] = true;
    r
}
