//! How far `#[inline(always)]` may expand (the user's ruling 2 of round r14255). Three shapes
//! take clang to minutes, to an abort or to the OOM killer, measured: a chain of `always`
//! functions each calling the next at several sites (depth 13 built in 92 s against 0.2 s,
//! depth 14 crashed clang); a recursion of two or more `always` functions, which LLVM's
//! always-inliner inlines around until each function calls itself (a ring of six, each calling
//! the next at six sites, 72 s against 0.08 s); and one `always` function called from thousands
//! of functions (3,000 callers of a 4,000-statement one: 111 s at 10 GB). Lowering has the
//! direct call graph, so it demotes the user's `always` marks that would do so to the plain hint
//! (`inlinehint`), which LLVM's own threshold then governs. A demotion is reported, never an
//! error: the hint changes no output.
//!
//! [`bound`] is the decision, a pure function of the graph; [`apply`] reads a lowered program
//! into one and writes the demotions back.

use std::cmp::Reverse;
use std::collections::{BTreeSet, HashMap};

use super::mir::{Inline, MirFn, MirProgram, Origin, Stmt};
use crate::syntax::InlineHint;
use crate::syntax::Span;

/// The two bounds on what the user's `always` marks add, in lowered statements: to any one
/// function, and over the whole program. Measured on round r14255's generators (docs/core.md
/// §1.3): a function holding 4,096 added statements builds in under twice its unhinted time
/// (unbounded, 9.7 K took three times and 78 K sixty), and a program adding 16,384 over many
/// functions in under 1.7 times (32,768: up to three times).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    pub function: u64,
    pub program: u64,
}

/// `weir build`'s budget.
pub const BUDGET: Budget = Budget {
    function: 4096,
    program: 16384,
};

/// How a unit is called.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    /// As LLVM decides: a call to it adds nothing to its caller.
    Call,
    /// Lowering's own `alwaysinline` (a closure, drop glue, a `tail` clause, a `with` body):
    /// inlined, and never demoted.
    Lowering,
    /// The user's `#[inline(always)]`: inlined unless demoted.
    User,
}

/// A unit of the direct call graph: its own size in statements, how it is called, its direct
/// calls as (callee, number of call sites), and the key that orders it where nothing else does
/// (its function's name and line, never lowering's numbering).
#[derive(Clone, Debug)]
pub struct Unit {
    pub size: u64,
    pub mark: Mark,
    pub calls: Vec<(usize, u64)>,
    pub key: String,
}

/// Why a `User` mark is demoted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// The unit is in a recursion of two or more units (`through` is the unit of it it calls),
    /// which LLVM's always-inliner inlines around until each unit calls itself.
    Recursion { through: usize },
    /// Inlined at every call, the unit would add `adds` statements to unit `into`, where the
    /// user's marks add `total`, past the function budget.
    Function { into: usize, adds: u64, total: u64 },
    /// Inlined at every call, the unit would add `adds` statements over the program, where the
    /// user's marks add `total`, past the program budget.
    Program { adds: u64, total: u64 },
}

/// A user's `always` on unit `unit` demoted to the plain hint, and why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Demotion {
    pub unit: usize,
    pub why: Why,
}

/// Which `User` marks of `units` are demoted, in the order demoted; every mark not listed stays.
///
/// 1. *Recursion.* Every `User` unit in a strongly connected component of two or more units of
///    the calls to marked units is demoted: LLVM inlines such a recursion around until each
///    function calls itself (about k^(r−1) copies for r units each calling the next at k sites),
///    so it has no bounded expansion. A unit calling only itself keeps its mark: LLVM never
///    inlines a function into itself.
/// 2. *Function.* A unit's expansion is its size plus, at each call site of an inlined unit (a
///    `Lowering` mark, or a `User` one not demoted) outside its component, that unit's
///    expansion; what the user's marks add to it is its expansion less its expansion with
///    lowering's marks alone. Units are taken callees first. Where one is past
///    `budget.function`, the `User` unit whose demotion removes the most from it (its copies
///    there times its expansion) is demoted, until it is within.
/// 3. *Program.* What the user's marks add over the program is that sum over the units not
///    inlined; past `budget.program`, the `User` unit whose demotion removes the most from it
///    (its copies over the program times its expansion, less what it adds as a function of its
///    own) is demoted, until it is within or no demotion removes anything.
///
/// Ties go to the least `key`, and units are taken in an order fixed by the keys, so the answer
/// does not depend on how the units are numbered. A demotion only shrinks expansions, so a unit
/// within the budget stays so.
pub fn bound(units: &[Unit], budget: Budget) -> Vec<Demotion> {
    let mut out = Vec::new();
    if !units.iter().any(|u| u.mark == Mark::User) {
        return out;
    }
    let (order, comp) = components(units);
    let mut inlined: Vec<bool> = units.iter().map(|u| u.mark != Mark::Call).collect();
    let key = |u: usize| &units[u].key;

    // 1. Recursions.
    let mut members: Vec<usize> = (0..units.len()).collect();
    members.sort_by(|&a, &b| key(a).cmp(key(b)));
    for &u in &members {
        let through = (units[u].calls.iter())
            .map(|&(g, _)| g)
            .filter(|&g| g != u && comp[g] == comp[u] && units[g].mark != Mark::Call)
            .min_by(|&a, &b| key(a).cmp(key(b)));
        if let (Mark::User, Some(through)) = (units[u].mark, through) {
            inlined[u] = false;
            out.push(Demotion {
                unit: u,
                why: Why::Recursion { through },
            });
        }
    }

    // 2. Each function.
    let base = expansions(units, &order, &comp, |g| units[g].mark == Mark::Lowering);
    let mut full = expansions(units, &order, &comp, |g| inlined[g]);
    let pos: Vec<usize> = {
        let mut p = vec![0; units.len()];
        for (i, &f) in order.iter().enumerate() {
            p[f] = i;
        }
        p
    };
    for &f in &order {
        loop {
            let total = full[f].saturating_sub(base[f]);
            if total <= budget.function {
                break;
            }
            let copies = copies(units, &order[..=pos[f]], &comp, &inlined, |u| u == f);
            // `f`'s own body is not an addition to it.
            let removes = |g: usize, c: u64| match g == f {
                true => 0,
                false => c.saturating_mul(full[g]),
            };
            let (unit, adds) = most(units, &copies, &inlined, removes)
                .expect("an addition past the budget comes from an inlined `User` unit");
            inlined[unit] = false;
            out.push(Demotion {
                unit,
                why: Why::Function {
                    into: f,
                    adds,
                    total,
                },
            });
            full = expansions(units, &order, &comp, |g| inlined[g]);
        }
    }

    // 3. The program.
    loop {
        let total = (0..units.len())
            .filter(|&f| !inlined[f])
            .map(|f| full[f].saturating_sub(base[f]))
            .fold(0, u64::saturating_add);
        if total <= budget.program {
            break;
        }
        let copies = copies(units, &order, &comp, &inlined, |u| !inlined[u]);
        let removes = |g: usize, c: u64| {
            let own = full[g].saturating_sub(base[g]);
            c.saturating_mul(full[g]).saturating_sub(own)
        };
        let Some((unit, _)) = most(units, &copies, &inlined, removes) else {
            break;
        };
        inlined[unit] = false;
        out.push(Demotion {
            unit,
            why: Why::Program {
                adds: copies[unit].saturating_mul(full[unit]),
                total,
            },
        });
        full = expansions(units, &order, &comp, |g| inlined[g]);
    }
    out
}

/// The inlined `User` unit with the most `removes` (of its unit and its copies), more than
/// none, ties to the least key, with that amount.
fn most(
    units: &[Unit],
    copies: &[u64],
    inlined: &[bool],
    removes: impl Fn(usize, u64) -> u64,
) -> Option<(usize, u64)> {
    (0..units.len())
        .filter(|&g| units[g].mark == Mark::User && inlined[g] && copies[g] > 0)
        .map(|g| (g, removes(g, copies[g])))
        .filter(|&(_, r)| r > 0)
        .min_by(|&(a, ra), &(b, rb)| {
            (Reverse(ra), &units[a].key).cmp(&(Reverse(rb), &units[b].key))
        })
}

/// How many copies of each unit the units `from` hold once inlined: 1 for each of them, and
/// through each inlined call outside a component the caller's copies times its sites; `order`
/// lists callees first and every unit `from` holds.
fn copies(
    units: &[Unit],
    order: &[usize],
    comp: &[usize],
    inlined: &[bool],
    from: impl Fn(usize) -> bool,
) -> Vec<u64> {
    let mut c = vec![0u64; units.len()];
    for &u in order.iter().rev() {
        if from(u) {
            c[u] = c[u].saturating_add(1);
        } else if !inlined[u] {
            continue;
        }
        for &(g, n) in &units[u].calls {
            if inlined[g] && comp[g] != comp[u] {
                c[g] = c[g].saturating_add(c[u].saturating_mul(n));
            }
        }
    }
    c
}

/// Each unit's expansion when the units `inlined` says are inlined at their calls, computed in
/// `order` (callees first), a call within a component adding nothing.
fn expansions(
    units: &[Unit],
    order: &[usize],
    comp: &[usize],
    inlined: impl Fn(usize) -> bool,
) -> Vec<u64> {
    let mut x = vec![0u64; units.len()];
    for &f in order {
        let added: u64 = (units[f].calls.iter())
            .filter(|&&(g, _)| inlined(g) && comp[g] != comp[f])
            .map(|&(g, n)| n.saturating_mul(x[g]))
            .fold(0, u64::saturating_add);
        x[f] = units[f].size.saturating_add(added);
    }
    x
}

/// The strongly connected components of the calls to units with a mark (Tarjan's, without
/// recursion), and an order of every unit that puts a callee's component before its callers'
/// and is otherwise fixed by the keys (a component ready first by its least key, its units by
/// key): the order and each unit's component (its least-keyed unit).
fn components(units: &[Unit]) -> (Vec<usize>, Vec<usize>) {
    const NONE: usize = usize::MAX;
    let n = units.len();
    let (mut index, mut low, mut root) = (vec![NONE; n], vec![0; n], vec![NONE; n]);
    let (mut on_stack, mut stack) = (vec![false; n], Vec::new());
    let mut next = 0;
    for start in 0..n {
        if index[start] != NONE {
            continue;
        }
        // (unit, how many of its calls are looked at)
        let mut work: Vec<(usize, usize)> = vec![(start, 0)];
        index[start] = next;
        low[start] = next;
        next += 1;
        stack.push(start);
        on_stack[start] = true;
        while let Some(&mut (f, ref mut taken)) = work.last_mut() {
            if let Some(&(g, _)) = units[f].calls.get(*taken) {
                *taken += 1;
                if units[g].mark == Mark::Call {
                    continue;
                }
                if index[g] == NONE {
                    index[g] = next;
                    low[g] = next;
                    next += 1;
                    stack.push(g);
                    on_stack[g] = true;
                    work.push((g, 0));
                } else if on_stack[g] {
                    low[f] = low[f].min(index[g]);
                }
                continue;
            }
            work.pop();
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[f]);
            }
            if low[f] == index[f] {
                loop {
                    let g = stack.pop().expect("the component's root is on the stack");
                    on_stack[g] = false;
                    root[g] = f;
                    if g == f {
                        break;
                    }
                }
            }
        }
    }
    // Name each component by its least-keyed unit, then take the components callees first,
    // the least key first among those ready.
    let mut comp = vec![NONE; n];
    let mut by_key: Vec<usize> = (0..n).collect();
    by_key.sort_by(|&a, &b| units[a].key.cmp(&units[b].key).then(a.cmp(&b)));
    for &u in &by_key {
        if comp[root[u]] == NONE {
            comp[root[u]] = u;
        }
    }
    let comp: Vec<usize> = (0..n).map(|u| comp[root[u]]).collect();
    let rank: Vec<usize> = {
        let mut r = vec![0; n];
        for (i, &u) in by_key.iter().enumerate() {
            r[u] = i;
        }
        r
    };
    let mut members: HashMap<usize, Vec<usize>> = HashMap::new();
    for &u in &by_key {
        members.entry(comp[u]).or_default().push(u);
    }
    // A component waits on each distinct component of marked units it calls: those calls are
    // the components' DAG (a call of an unmarked unit may close a cycle, and adds nothing).
    let mut waits: HashMap<usize, BTreeSet<usize>> = HashMap::new();
    let mut callers: HashMap<usize, Vec<usize>> = HashMap::new();
    for u in 0..n {
        for &(g, _) in &units[u].calls {
            let marked = units[g].mark != Mark::Call;
            if marked && comp[g] != comp[u] && waits.entry(comp[u]).or_default().insert(comp[g]) {
                callers.entry(comp[g]).or_default().push(comp[u]);
            }
        }
    }
    let mut ready: BTreeSet<(usize, usize)> = (members.keys())
        .filter(|c| waits.get(c).is_none_or(BTreeSet::is_empty))
        .map(|&c| (rank[c], c))
        .collect();
    let mut order = Vec::with_capacity(n);
    while let Some((_, c)) = ready.pop_first() {
        order.extend(&members[&c]);
        for &caller in callers.get(&c).map_or(&[][..], Vec::as_slice) {
            let w = waits.get_mut(&caller).expect("a caller waits");
            w.remove(&c);
            if w.is_empty() {
                ready.insert((rank[caller], caller));
            }
        }
    }
    debug_assert_eq!(order.len(), n, "every unit is ordered");
    (order, comp)
}

/// A unit as a note names it: its function or clause and where it is declared, or what the
/// lowering made it for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Named {
    pub item: String,
    pub at: Option<Span>,
}

/// A function or clause the user marked `always` and the budget demoted, as `weir build` notes
/// it: where it is declared, and why (`Why`, its units named).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Demoted {
    pub item: String,
    pub at: Span,
    pub why: Reason,
}

/// `Why`, with its units named.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reason {
    Recursion { through: Named },
    Function { into: Named, adds: u64, total: u64 },
    Program { adds: u64, total: u64 },
}

/// A statement that is code, not a mark (`Loc`, `FrameChunk`).
fn is_code(s: &Stmt) -> bool {
    !matches!(s, Stmt::Loc(_) | Stmt::FrameChunk { .. })
}

/// The function a statement calls directly, if any.
fn direct_callee(s: &Stmt) -> Option<&str> {
    match s {
        Stmt::Call {
            callee: super::mir::Callee::Fn(f),
            ..
        }
        | Stmt::StepCall {
            func: f, via: None, ..
        } => Some(f),
        _ => None,
    }
}

/// How a note names function `f`: the function or clause it was lowered from, else what the
/// lowering made it for.
fn named(f: &MirFn, origin: Option<&Origin>) -> Named {
    match origin {
        Some(o) => Named {
            item: o.item.clone(),
            at: Some(o.at),
        },
        None => {
            let item = if f.name.starts_with("w.with_body_") {
                "a `with` body"
            } else if f.name.starts_with("w.clos") {
                "a closure"
            } else if f.name.starts_with("w.drop") {
                "drop glue"
            } else if f.name.starts_with("w.finally") {
                "a `finally`"
            } else {
                f.name.as_str()
            };
            Named {
                item: item.to_string(),
                at: None,
            }
        }
    }
}

/// `prog`'s direct call graph for [`bound`]: a unit per function, its size its statements and
/// blocks, its key its function's name and line (else its symbol without lowering's number); a
/// unit marked `alwaysinline` is `User` when its origin carries the user's `always`.
fn graph(prog: &MirProgram, origins: &[Option<&Origin>]) -> Vec<Unit> {
    let at: HashMap<&str, usize> = (prog.fns.iter().enumerate())
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    (prog.fns.iter().zip(origins))
        .map(|(f, origin)| {
            let mut calls: Vec<(usize, u64)> = Vec::new();
            let mut size = f.blocks.len() as u64;
            for s in f.blocks.iter().flat_map(|b| &b.stmts) {
                size += u64::from(is_code(s));
                let Some(&g) = direct_callee(s).and_then(|c| at.get(c)) else {
                    continue;
                };
                match calls.iter_mut().find(|(h, _)| *h == g) {
                    Some((_, n)) => *n += 1,
                    None => calls.push((g, 1)),
                }
            }
            let user = origin.is_some_and(|o| o.hint == Some(InlineHint::Always));
            let mark = match f.inline {
                Inline::Always if user => Mark::User,
                Inline::Always => Mark::Lowering,
                _ => Mark::Call,
            };
            let bare = f.name.rsplit_once('.').map_or(&*f.name, |(s, _)| s);
            // Item numbers follow the source, so the key moves with no reordering of calls.
            let key = match origin {
                Some(o) => format!(
                    "{}\u{0}{:?}\u{0}{:010}\u{0}{:010}\u{0}{bare}",
                    o.item,
                    o.at.file,
                    o.at.item.index(),
                    o.at.lo
                ),
                None => format!("\u{1}{bare}"),
            };
            Unit {
                size,
                mark,
                calls,
                key,
            }
        })
        .collect()
}

/// Bounds `prog`'s user `always` marks by `budget` ([`bound`]), demoting each it names to the
/// plain hint: the demoted declarations, one each (a generic's instances together), in the
/// order first demoted. Reads nothing when no unit carries a user's `always`, so a program
/// without one is emitted as it was.
pub fn apply(prog: &mut MirProgram, budget: Budget) -> Vec<Demoted> {
    if !(prog.origins.iter()).any(|o| o.hint == Some(InlineHint::Always)) {
        return Vec::new();
    }
    let by_sym: HashMap<&str, &Origin> =
        (prog.origins.iter()).map(|o| (o.sym.as_str(), o)).collect();
    let origins: Vec<Option<&Origin>> = (prog.fns.iter())
        .map(|f| by_sym.get(f.name.as_str()).copied())
        .collect();
    let demotions = bound(&graph(prog, &origins), budget);
    let name = |u: usize| named(&prog.fns[u], origins[u]);
    let mut out: Vec<Demoted> = Vec::new();
    for d in &demotions {
        let o = origins[d.unit].expect("a `User` unit has its origin");
        let why = match d.why {
            Why::Recursion { through } => Reason::Recursion {
                through: name(through),
            },
            Why::Function { into, adds, total } => Reason::Function {
                into: name(into),
                adds,
                total,
            },
            Why::Program { adds, total } => Reason::Program { adds, total },
        };
        // A generic's instances are one note (one declaration, one span): the first reason, or
        // the largest addition.
        match out.iter_mut().find(|x| x.at == o.at) {
            Some(x) => {
                if let (Reason::Function { adds: was, .. }, Reason::Function { adds, .. }) =
                    (&x.why, &why)
                    && adds > was
                {
                    x.why = why;
                }
            }
            None => out.push(Demoted {
                item: o.item.clone(),
                at: o.at,
                why,
            }),
        }
    }
    for d in &demotions {
        prog.fns[d.unit].inline = Inline::Hint;
    }
    out
}

#[cfg(test)]
mod tests;
