//! Compile-time evaluation (systems.md §12; R-Comptime, W-Const): the values of a program's
//! `const` items, computed in rounds. Each round writes the values found so far into the
//! program (`syntax::fill_values`), checks only the reach of the `const`s it may evaluate
//! (`check::report_reach`: the units their initialisers run and what those checks read,
//! reusing the previous round's instance checks), and runs each `const` whose dependencies have
//! values and whose reach checked clean on the interpreter under the compile-time root
//! (`interp::eval_const`). The last round's program is the analysis's; its check
//! (`Analysis::report`) reuses the rounds' instance checks (`Seed`).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::check::{self, ConstGraph, DeclEdit, Index, ItemSet, Prior, Report, Watch};
use crate::interp::{self, Limit, Limits, Obligation, Stop};
use crate::syntax::{
    self, CanonDecl, ConstDecl, ConstEval, ConstTable, ConstValue, EffectDecl, EnumDecl,
    ExternDecl, Fault, FnDecl, Frozen, HandlerDecl, IntTy, ItemRef, LimitItem, Program, Span,
    Stopped, StructDecl, Ty, subst_for,
};

/// A declaration the evaluation of a `const` may read, as the unvalued parse shows it: an
/// `ItemRef`, owned.
#[derive(Debug, PartialEq)]
enum Decl {
    Effect(EffectDecl),
    Bound(LimitItem),
    Struct(StructDecl),
    Enum(EnumDecl),
    Fn(FnDecl),
    Extern(ExternDecl),
    Handler(HandlerDecl),
    Const(ConstDecl),
    Canon(CanonDecl),
}

impl From<ItemRef<'_>> for Decl {
    fn from(i: ItemRef) -> Decl {
        match i {
            ItemRef::Effect(d) => Decl::Effect(d.clone()),
            ItemRef::Limit(d) => Decl::Bound(d.clone()),
            ItemRef::Struct(d) => Decl::Struct(d.clone()),
            ItemRef::Enum(d) => Decl::Enum(d.clone()),
            // An inline hint is native code's alone: no evaluation reads it.
            ItemRef::Fn(d) => Decl::Fn(FnDecl {
                inline: None,
                ..d.clone()
            }),
            ItemRef::Extern(d) => Decl::Extern(d.clone()),
            ItemRef::Handler(d) => {
                let mut h = d.clone();
                h.clauses.iter_mut().for_each(|c| c.inline = None);
                Decl::Handler(h)
            }
            ItemRef::Const(d) => Decl::Const(d.clone()),
            ItemRef::Canon(d) => Decl::Canon(d.clone()),
        }
    }
}

/// What the evaluation of one `const` reads of the unvalued parse (R-Comptime clause 6): its
/// declaration and every declaration its initialiser reaches by name (`ConstGraph::reach`: the
/// bodies a run may enter and the types it builds), and the `const`s it reads. A declaration
/// many `const`s reach is shared: a chain of `n` `const`s holds `n²/2` handles, not copies.
#[derive(Debug, PartialEq)]
struct Reads {
    decls: Vec<Arc<Decl>>,
    deps: Vec<String>,
}

/// What the rounds read of the unvalued parse's `const`s, by position in `consts`. Filling
/// values in changes no name, so none of it changes across the rounds: it is computed once.
struct Order {
    /// Per `const`, the positions of its dependencies (`ConstGraph::deps`; of a name declared
    /// twice, the first).
    deps: Vec<Vec<usize>>,
    /// Per `const`, its reach (`ConstGraph::reach`).
    reach: Vec<ItemSet>,
    /// Some item name is declared twice (`ConstGraph::declares_twice`).
    twice: bool,
}

/// Each `const` of the unvalued parse `first`: what it reads (`Reads`), by name, and its place
/// in the order of evaluation.
fn reads_of(first: &Program) -> (HashMap<String, Reads>, Order) {
    let graph = ConstGraph::new(first);
    // Every item in `Reads::decls` order, copied when a reach first meets it.
    let all: Vec<ItemRef> = first.items().collect();
    let mut made: Vec<Option<Arc<Decl>>> = vec![None; all.len()];
    let mut at: HashMap<&str, usize> = HashMap::new();
    for (k, c) in first.consts.iter().enumerate() {
        at.entry(c.name.as_str()).or_insert(k);
    }
    let mut reads = HashMap::new();
    let mut order = Order {
        deps: Vec::with_capacity(first.consts.len()),
        reach: Vec::with_capacity(first.consts.len()),
        twice: graph.declares_twice(),
    };
    for c in &first.consts {
        let r = graph.reach(c.span.item);
        let decls = (all.iter().zip(&mut made))
            .filter(|(item, _)| r.contains(&item.span().item))
            .map(|(&item, d)| Arc::clone(d.get_or_insert_with(|| Arc::new(item.into()))))
            .collect();
        let ds = graph.deps_in(&r);
        order.deps.push(ds.iter().map(|d| at[d]).collect());
        order.reach.push(r);
        let ds = ds.into_iter().map(String::from).collect();
        reads.insert(c.name.clone(), Reads { decls, deps: ds });
    }
    (reads, order)
}

/// One `const`'s evaluation, kept for the next analysis of an edited program: its value stands
/// while what it reads is unchanged and its dependencies have the evaluations they had then
/// (`deps`, in the order of `reads.deps`).
#[derive(Debug)]
struct Kept {
    name: String,
    reads: Reads,
    deps: Vec<ConstEval>,
    eval: ConstEval,
}

/// Every `const` evaluation an analysis ran or reused, with what each read
/// (`Analysis::reanalyse`).
#[derive(Debug, Default)]
pub struct Record {
    kept: Vec<Kept>,
}

/// A check `check::report` may reuse: its report, and what it checked.
pub struct Seed {
    report: Box<Report>,
    was: Was,
}

/// What a `Seed`'s report checked.
enum Was {
    /// The program at hand (a round's, or at the end the analysis's) as `fill_values` filled
    /// it with this table.
    Filled(ConstTable),
    Program(Box<Program>),
}

impl Seed {
    /// The check `report` of `program`.
    pub fn new(program: Program, report: Report) -> Seed {
        Seed {
            report: Box::new(report),
            was: Was::Program(Box::new(program)),
        }
    }

    /// This check, holding what it checked as a program: `at_hand` as it was filled when
    /// checked, if the check was of the program at hand.
    pub fn holding(self, at_hand: Program) -> Seed {
        let was = match self.was {
            Was::Program(p) => Was::Program(p),
            Was::Filled(t) => {
                let mut p = at_hand;
                syntax::fill_values(&mut p, &t);
                Was::Program(Box::new(p))
            }
        };
        Seed { was, ..self }
    }

    /// What a check of `prog` may reuse of it (`check::declarations_edit`): all of a check of
    /// `prog` itself with other values, of which `check::report` reuses what they leave
    /// unchanged.
    fn fit(&self, prog: &Program) -> DeclEdit {
        match &self.was {
            Was::Program(p) => check::declarations_edit(p, prog),
            Was::Filled(_) => DeclEdit::Same,
        }
    }

    fn prior(&self) -> Prior<'_> {
        match &self.was {
            Was::Program(p) => Prior::Program(p),
            Was::Filled(t) => Prior::Filled(t),
        }
    }

    pub(crate) fn reuse(&self) -> (Prior<'_>, &Report) {
        (self.prior(), &self.report)
    }

    /// `check::report` of `prog`, reusing this check, which stays for a later one.
    pub fn report(&self, prog: &Program, watch: Option<Watch<'_>>) -> Option<Report> {
        check::report(prog, Some(self.reuse()), watch)
    }

    /// `check::report_reach` of `prog`, reusing this check.
    fn report_reach<'p>(
        &self,
        prog: &'p Program,
        reach: &ItemSet,
        watch: Option<Watch<'p>>,
    ) -> Option<(Report, Index<'p>)> {
        check::report_reach(prog, reach, Some(self.reuse()), watch)
    }
}

/// Why `c`'s run gave no value, as R-Comptime reports it (clause 5).
fn stopped(c: &ConstDecl, (stop, at): (Stop, Span)) -> Stopped {
    let n = &c.name;
    let (msg, note, fault) = match stop {
        Stop::Halt(m) => (
            format!("evaluating `{n}` halts: \"{m}\""),
            Some((at, "the panic site".to_string())),
            Fault::Program,
        ),
        Stop::Fatal(fatal) => (
            format!("evaluating `{n}` halts: \"{}\"", fatal.0),
            Some((fatal.1, "the panic site".to_string())),
            Fault::Program,
        ),
        Stop::Limit(Limit::Fuel) => (
            format!(
                "evaluating `{n}` exhausts its {} million units of fuel per `const`: split the computation over several `const`s, or compute the value at start-up",
                FUEL / 1_000_000
            ),
            None,
            Fault::Program,
        ),
        Stop::Limit(l) => (
            format!("evaluating `{n}` exhausts the compile-time {l} limit"),
            None,
            Fault::Program,
        ),
        Stop::Foreign(x) => (
            format!(
                "evaluating `{n}` calls the extern `{x}`: compile-time evaluation runs no foreign code"
            ),
            Some((at, "the call".to_string())),
            Fault::Program,
        ),
        Stop::Violation(m, Obligation::Unsafe, d) => (
            format!("evaluating `{n}` trips the `{m}` monitor: {d}"),
            Some((
                at,
                "the `unsafe` code that broke its obligation".to_string(),
            )),
            Fault::Program,
        ),
        Stop::Violation(m, Obligation::Checker, d) => (
            format!(
                "internal error: evaluating `{n}`, which checked clean, trips the `{m}` monitor: {d} (a soundness bug)"
            ),
            Some((at, "here".to_string())),
            Fault::Checker,
        ),
        Stop::IllFormed(op) => (
            format!(
                "internal error: evaluating `{n}`, which checked clean, ends ill-formed: {op} (a soundness bug)"
            ),
            Some((at, "here".to_string())),
            Fault::Checker,
        ),
        Stop::Pruned => unreachable!("a run without sleep sets is never pruned"),
    };
    Stopped { msg, note, fault }
}

/// The first `isize` or `usize` part of `v` (of type `ty`) outside the 32-bit range, which a
/// value must fit to be the same on every target (R-Comptime clause 4).
fn too_wide(prog: &Program, ty: &Ty, v: &Frozen) -> Option<(IntTy, i128)> {
    match (ty, v) {
        (Ty::Fixed(it @ IntTy::Isize), Frozen::Int(n)) => {
            (i32::try_from(*n).is_err()).then_some((*it, *n))
        }
        (Ty::Fixed(it @ IntTy::Usize), Frozen::Int(n)) => {
            (u32::try_from(*n).is_err()).then_some((*it, *n))
        }
        (Ty::Array(_, t), Frozen::Array(vs)) => vs.iter().find_map(|v| too_wide(prog, t, v)),
        (Ty::Named(n, _, targs), Frozen::Struct(fs)) => {
            let s = prog.structs.iter().find(|s| s.name == *n)?;
            let sub = subst_for(&s.tparams, targs);
            (s.fields.iter().zip(fs)).find_map(|(f, v)| too_wide(prog, &f.ty.subst_ty(&sub), v))
        }
        (Ty::Named(n, _, targs), Frozen::Variant(name, ps)) => {
            let e = prog.enums.iter().find(|e| e.name == *n)?;
            let var = e.variants.iter().find(|v| v.name == *name)?;
            let sub = subst_for(&e.tparams, targs);
            (var.fields.iter().zip(ps)).find_map(|((t, _), v)| too_wide(prog, &t.subst_ty(&sub), v))
        }
        _ => None,
    }
}

/// The fuel one `const`'s run may spend (R-Comptime clause 5): ten times what `Limits::DEFAULT`
/// gives each path of a test or an exploration, which run many, since a `const` runs once, on one
/// path, and a table of a few thousand entries of a few dozen steps each needs millions of
/// steps. About a second of a gate build's interpreter on `loop {}`; an editor's next edit
/// cancels the run sooner (`eval_const`'s `cancel`).
const FUEL: u64 = 10_000_000;

/// `c`'s evaluation: one run of its initialiser under the compile-time root, `idx` being the
/// index of the check its reach passed (its literal widths), stopped once `cancel` is set.
fn run(idx: &Index, prog: &Program, c: &ConstDecl, cancel: Option<&AtomicBool>) -> ConstEval {
    let limits = Limits {
        fuel: FUEL,
        ..Limits::default()
    };
    let v = match interp::eval_const(idx, c, limits, cancel) {
        Ok(v) => v,
        Err(stop) => return ConstEval::Failed(Some(Arc::new(stopped(c, stop)))),
    };
    match too_wide(prog, &c.ty, &v) {
        Some((it, n)) => ConstEval::Failed(Some(Arc::new(Stopped {
            msg: format!(
                "the value of `{}` holds the `{it}` {n}, outside the 32-bit range: a compile-time `{it}` fits every target",
                c.name
            ),
            note: None,
            fault: Fault::Program,
        }))),
        None => ConstEval::Value(Arc::new(ConstValue {
            ty: c.ty.clone(),
            value: v,
        })),
    }
}

/// Why `evaluate` gave no program, with what a later evaluation may reuse.
pub enum Unevaluated {
    /// `watch`'s cancel became true: the check is the rounds', if one ran.
    Cancelled(Option<(Seed, Record)>),
    /// A `const`'s run may enter a function whose body was not loaded, a header's
    /// (`IfaceEntry::opaque`): the program is to be loaded whole.
    Headers(Option<(Seed, Record)>),
}

/// Whether one of `reach` holds a function of `prog` whose body was not loaded.
fn enters_header(prog: &Program, reach: &[ItemSet]) -> bool {
    let opaque = |f: &&FnDecl| (prog.interfaces.entries.get(&f.name)).is_some_and(|e| e.opaque);
    (prog.fns.iter().filter(opaque)).any(|f| reach.iter().any(|r| r.contains(&f.span.item)))
}

/// Whether evaluating `prog`, the unvalued parse, is `Unevaluated::Headers`.
pub fn needs_bodies(prog: &Program) -> bool {
    let graph = ConstGraph::new(prog);
    let reach: Vec<ItemSet> = (prog.consts.iter())
        .map(|c| graph.reach(c.span.item))
        .collect();
    enters_header(prog, &reach)
}

/// An analysis's evaluation: its program with the values, the check its `check::report` reuses,
/// and what the next analysis may reuse of the values.
pub struct Evaluated {
    pub program: Program,
    pub seed: Option<Seed>,
    pub record: Record,
}

/// The values of `first`'s `const`s and the program with them, with the check the program's
/// `check::report` reuses: the last a round ran, `check::report_reach` of the reaches of the
/// `const`s it decided, or `prev`'s. `first` is the unvalued parse; each round writes the values
/// found so far into it (`syntax::fill_values`). `prev` is an earlier analysis's check and record,
/// whose instance checks and values are reused where their keys are unchanged. `Err` is why there
/// is none.
pub fn evaluate(
    first: Program,
    prev: Option<(Seed, Record)>,
    watch: Option<Watch<'_>>,
) -> Result<Evaluated, Unevaluated> {
    let names: Vec<String> = first.consts.iter().map(|c| c.name.clone()).collect();
    let (mut reads, order) = reads_of(&first);
    if enters_header(&first, &order.reach) {
        return Err(Unevaluated::Headers(prev));
    }
    let deps = &order.deps;
    // A `const` among its own dependencies is a cycle (W-Const clause 2).
    let cyclic: Vec<bool> = (deps.iter().enumerate())
        .map(|(k, ds)| ds.iter().any(|&d| names[d] == names[k]))
        .collect();
    // Per `const`, how many of its dependencies (in `deps` order) are known decided: the table
    // only grows, so each round resumes where the last stopped, and a chain of `n` costs
    // `O(n²)` lookups over its `n` rounds, not a reach per pending `const` per round.
    let mut decided = vec![0; deps.len()];
    let mut table = ConstTable::new();
    // The `const`s whose values ran (or were reused) in this analysis: what `keep` records.
    let mut ran: HashSet<String> = HashSet::new();
    // The reused evaluations not yet confirmed, values and failures alike: each stands only
    // while its reach still checks clean, as a run needs (R-Comptime).
    let mut reused: HashSet<String> = HashSet::new();
    // The earlier analysis's check, kept until a round's program has its declarations, and the
    // last round's.
    let (mut earlier, record) = prev.unzip();
    let mut last: Option<Seed> = None;
    if let Some(rec) = &record {
        // Values whose reads are unchanged, in dependency order: a key reads its dependencies',
        // and a `const`'s dependencies are fewer than those of one that depends on it.
        let mut same: Vec<&Kept> = (rec.kept.iter())
            .filter(|k| reads.get(&k.name) == Some(&k.reads))
            .collect();
        same.sort_by_key(|k| k.reads.deps.len());
        loop {
            let before = table.len();
            for k in &same {
                if table.contains_key(&k.name)
                    || !(k.reads.deps.iter().zip(&k.deps)).all(|(d, v)| table.get(d) == Some(v))
                {
                    continue;
                }
                table.insert(k.name.clone(), k.eval.clone());
                ran.insert(k.name.clone());
                reused.insert(k.name.clone());
            }
            if table.len() == before {
                break;
            }
        }
    }
    let mut prog = first;
    // The table last written into `prog`; the unvalued parse has none.
    let mut filled = ConstTable::new();
    loop {
        if filled != table {
            syntax::fill_values(&mut prog, &table);
            filled = table.clone();
        }
        let mut changed = false;
        let mut pending = 0;
        // The pending `const`s whose dependencies this round's program has decided: each is
        // evaluated if they all have values and its reach checks clean, else has none.
        let mut ready: Vec<(usize, &ConstDecl)> = Vec::new();
        for (k, c) in prog.consts.iter().enumerate() {
            if filled.contains_key(&c.name) {
                continue;
            }
            pending += 1;
            if cyclic[k] {
                table.insert(c.name.clone(), ConstEval::Failed(None));
                changed = true;
                continue;
            }
            let ds = &deps[k];
            while decided[k] < ds.len() && filled.contains_key(&names[ds[decided[k]]]) {
                decided[k] += 1;
            }
            if decided[k] == ds.len() {
                ready.push((k, c));
            }
        }
        let valued = |k: usize, table: &ConstTable| {
            (deps[k].iter()).all(|&d| table[names[d].as_str()].value().is_some())
        };
        // The round checks the reach of every `const` it may evaluate, and of every reused
        // value: the units their initialisers run and the checks those read, not the whole
        // program.
        let checked: Vec<usize> = (ready.iter())
            .filter(|&&(k, _)| valued(k, &table))
            .map(|&(k, _)| k)
            .chain((0..names.len()).filter(|&k| reused.contains(&names[k])))
            .collect();
        let mut dirty = ItemSet::default();
        let mut index = None;
        // A name declared twice stops every instance check (W-Name): nothing checks clean.
        let checkable = !order.twice;
        if checkable && !checked.is_empty() {
            let reach: ItemSet = (checked.iter())
                .flat_map(|&k| order.reach[k].iter().copied())
                .collect();
            // An earlier check of other declarations stays for the program's check, which may
            // have its declarations again.
            let fit = earlier.as_ref().map_or(DeclEdit::Whole, |s| s.fit(&prog));
            let seed = if fit != DeclEdit::Whole {
                &earlier
            } else {
                &last
            };
            let checked = match seed {
                Some(seed) => seed.report_reach(&prog, &reach, watch),
                None => check::report_reach(&prog, &reach, None, watch),
            };
            let Some((report, idx)) = checked else {
                // The rounds' last check holds what it reused of the earlier one.
                let back = earlier.or_else(|| last.map(|s| s.holding(prog)));
                return Err(Unevaluated::Cancelled(
                    back.map(|s| (s, record.unwrap_or_default())),
                ));
            };
            if fit == DeclEdit::Same {
                earlier = None;
            }
            // A pending `const` is R-Comptime "not evaluated": evaluation, not a check, decides
            // it.
            dirty = (report.diags.iter())
                .filter(|d| d.stops_evaluation())
                .map(|d| d.span.item)
                .collect();
            index = Some(idx);
            last = Some(Seed {
                report: Box::new(report),
                was: Was::Filled(filled.clone()),
            });
        }
        let clean = |k: usize| checkable && order.reach[k].is_disjoint(&dirty);
        for (k, c) in prog.consts.iter().enumerate() {
            if reused.remove(&c.name) && !clean(k) {
                table.insert(c.name.clone(), ConstEval::Failed(None));
                ran.remove(&c.name);
                changed = true;
            }
        }
        // A cancelled watch stops the running evaluation at its next poll and the rounds before
        // the next; what the evaluations gave is dropped below.
        let cancelled = || watch.is_some_and(|w| w.cancel.load(Ordering::Relaxed));
        for &(k, c) in &ready {
            let eval = match &index {
                Some(_) if cancelled() => break,
                Some(idx) if valued(k, &table) && clean(k) => {
                    ran.insert(c.name.clone());
                    run(idx, &prog, c, watch.map(|w| w.cancel))
                }
                _ => ConstEval::Failed(None),
            };
            table.insert(c.name.clone(), eval);
            changed = true;
        }
        if index.is_some() && cancelled() {
            drop((ready, index));
            let back = earlier.or_else(|| last.map(|s| s.holding(prog)));
            return Err(Unevaluated::Cancelled(
                back.map(|s| (s, record.unwrap_or_default())),
            ));
        }
        if !changed {
            if pending == 0 {
                // The earlier analysis's check when it keeps the items in place, before the
                // last round's.
                let seed = match earlier {
                    Some(s) if s.fit(&prog) != DeclEdit::Whole => Some(s),
                    earlier => last.or(earlier),
                };
                return Ok(Evaluated {
                    program: prog,
                    seed,
                    record: keep(&names, &mut reads, &table, &ran),
                });
            }
            // Every pending `const` waits on another: a cycle W-Const reports.
            for c in &prog.consts {
                table
                    .entry(c.name.clone())
                    .or_insert(ConstEval::Failed(None));
            }
        }
    }
}

/// The record of this analysis's evaluations with what they read (`reads`, of the unvalued
/// parse), in the order of `names`. A `const` that ran no evaluation keeps nothing: the next
/// analysis decides it again.
fn keep(
    names: &[String],
    reads: &mut HashMap<String, Reads>,
    table: &ConstTable,
    ran: &HashSet<String>,
) -> Record {
    let kept = (names.iter())
        .filter(|n| ran.contains(*n))
        .filter_map(|n| {
            let reads = reads.remove(n)?;
            let deps = (reads.deps.iter())
                .map(|d| table.get(d).cloned())
                .collect::<Option<_>>()?;
            Some(Kept {
                name: n.clone(),
                deps,
                reads,
                eval: table.get(n)?.clone(),
            })
        })
        .collect();
    Record { kept }
}
