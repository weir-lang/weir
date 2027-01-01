//! The instance memo (docs/research/ide.md S4): every instance check a run of the rounds ran,
//! keyed by its code unit and what it read, so a check of an edited program reuses each check
//! whose key is unchanged instead of running it.
//!
//! An instance check is a function of its unit's declaration, the declarations it reads (its
//! *environment*: items without function, extern, clause and `finally` bodies, but with the
//! syntax of clause bodies a `with` reads, `walk::with_syntax`), which it finds by the names
//! its unit's text writes and, transitively, the names those declarations write (`readers`),
//! and what its `View` lends it, which it records as it reads (`view::Reads`): the published
//! summaries (the top of every lattice where none is), whether units may diverge (the
//! divergence call graph runs over bodies), and the round's memo of drop bodies' ghost atoms. A
//! check whose unit and environment are unchanged and whose reads see the values recorded has
//! the recorded result, so a run reusing it replays the rounds of a cold run exactly (core.md
//! §3.7, *Rounds*).

use std::cell::OnceCell;
use std::sync::Arc;

use crate::print;

use super::*;
use view::{GlueRead, Reads, SummaryRead, View};

// The CLI's per-user cache (`kept`) writes and reads the certificates.
pub(in crate::check) mod disk;

/// A code unit by name: its identity across two programs. It prints as diagnostics name its
/// body instance.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnitName {
    Fn(String),
    Extern(String),
    Handler(String),
    Drop(String),
    /// A `const`'s initialiser.
    Const(String),
}

impl UnitName {
    pub(in crate::check) fn of(u: Unit) -> UnitName {
        match u {
            Unit::Fn(n) => UnitName::Fn(n.into()),
            Unit::Extern(n) => UnitName::Extern(n.into()),
            Unit::Handler(n) => UnitName::Handler(n.into()),
            Unit::Drop(n) => UnitName::Drop(n.into()),
            Unit::Const(n) => UnitName::Const(n.into()),
        }
    }

    /// The unit of this name in `idx`'s program, if it has one: none for a unit that program
    /// left out unreached (`Program::unreached`), as for one it no longer declares.
    pub(in crate::check) fn resolve<'p>(&self, idx: &Index<'p>) -> Option<Unit<'p>> {
        let (UnitName::Fn(n)
        | UnitName::Extern(n)
        | UnitName::Handler(n)
        | UnitName::Drop(n)
        | UnitName::Const(n)) = self;
        if idx.program().unreached.names.contains(n) {
            return None;
        }
        match self {
            UnitName::Fn(n) => idx.fn_decl(n.as_str()).map(|f| Unit::Fn(&f.name)),
            UnitName::Extern(n) => idx.extern_decl(n.as_str()).map(|x| Unit::Extern(&x.name)),
            UnitName::Handler(n) => idx.handler(n.as_str()).map(|h| Unit::Handler(&h.name)),
            UnitName::Drop(n) => (idx.struct_decl(n.as_str()))
                .filter(|s| s.drop.is_some())
                .map(|s| Unit::Drop(&s.name)),
            UnitName::Const(n) => idx.const_decl(n.as_str()).map(|c| Unit::Const(&c.name)),
        }
    }

    /// The item declaring this unit in `idx`'s program, if it has one.
    fn item(&self, idx: &Index) -> Option<ItemId> {
        idx.unit_item(self.resolve(idx)?)
    }
}

impl fmt::Display for UnitName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnitName::Fn(n) | UnitName::Extern(n) => write!(f, "`{n}`"),
            UnitName::Handler(n) => write!(f, "handler `{n}`"),
            UnitName::Drop(n) => write!(f, "the drop glue of `{n}`"),
            UnitName::Const(n) => write!(f, "the initialiser of `{n}`"),
        }
    }
}

/// What an instance's checks read (`Report::reads`): a unit (its summary, or whether it may
/// diverge), or the ghost atoms of struct `S`'s drop body from the round's memo.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Read {
    Unit(UnitName),
    Ghost(String),
}

/// One instance check: what it read, in first-read order, and what it found.
#[derive(Debug)]
pub(in crate::check) struct Entry {
    pub(in crate::check) unit: Arc<UnitName>,
    pub(in crate::check) summaries: Vec<SummaryRead<Arc<UnitName>>>,
    diverges: Vec<(UnitName, Reach)>,
    cycles: Vec<(UnitName, UnitName, bool)>,
    pub(in crate::check) glue: Vec<GlueRead<String>>,
    /// The units whose code it runs without reading their summary (`Reads::reached`): a
    /// replay instantiates them as the check did, and reads nothing of them.
    pub(in crate::check) reached: Vec<UnitName>,
    /// What the rounds had settled its unit's bounds at (`Reads::floor`).
    floor: Vec<Constraint>,
    pub(in crate::check) summary: Arc<InstSummary>,
    pub(in crate::check) diags: Vec<Diag>,
    /// A function body's residual row (R-Residual); empty for other units.
    pub(in crate::check) residual: BTreeSet<Atom>,
    /// The width the check gave each of the unit's unsuffixed literals (R-IntLit): a reused
    /// check gives them as a run would (`Report::literals`).
    pub(in crate::check) literals: Literals,
}

impl Entry {
    /// The record of a check of `unit` that read `reads`, the units of whose summaries are
    /// `names`, and found `summary`, `diags`, `residual` and `literals`.
    pub(in crate::check) fn new(
        unit: Arc<UnitName>,
        reads: Reads,
        names: Vec<Arc<UnitName>>,
        summary: Arc<InstSummary>,
        diags: Vec<Diag>,
        residual: BTreeSet<Atom>,
        literals: Literals,
    ) -> Entry {
        let glue = |g: GlueRead<&str>| match g {
            GlueRead::Cached(n, v) => GlueRead::Cached(n.to_string(), v),
            GlueRead::Start(n) => GlueRead::Start(n.to_string()),
            GlueRead::End(n, v) => GlueRead::End(n.to_string(), v),
        };
        Entry {
            unit,
            summaries: (reads.summaries.into_iter().zip(names))
                .map(|(r, unit)| r.naming(unit))
                .collect(),
            diverges: (reads.diverges.into_iter())
                .map(|(u, d)| (UnitName::of(u), d))
                .collect(),
            cycles: (reads.cycles.into_iter())
                .map(|(a, b, d)| (UnitName::of(a), UnitName::of(b), d))
                .collect(),
            glue: reads.glue.into_iter().map(glue).collect(),
            reached: reads.reached.into_iter().map(UnitName::of).collect(),
            floor: reads.floor,
            summary,
            diags,
            residual,
            literals,
        }
    }
}

/// An earlier run's check of a unit whose declaration and environment are unchanged, with what
/// it read named in this run's program: the reads that depend on the round (the summaries, the
/// drop-glue memo) are left for `Reuse::replay` to compare, while those of the program alone
/// (its units' divergence and call-graph cycles) agreed when it was made (`Replayable::of`).
pub(in crate::check) struct Replayable<'p> {
    pub(in crate::check) entry: Arc<Entry>,
    /// The unit of each summary it read (`Entry::summaries`, in order), with whether it used it.
    pub(in crate::check) reads: Vec<(Unit<'p>, bool)>,
    /// The units whose code it runs unread (`Entry::reached`).
    pub(in crate::check) reached: Vec<Unit<'p>>,
    /// The struct of each use of the drop-glue memo (`Entry::glue`, in order).
    glue: Vec<&'p str>,
}

impl<'p> Replayable<'p> {
    /// `entry` named in `idx`'s program, if a check of its unit there may read what it read:
    /// each unit and struct it read is declared there, and the divergence call graph decides
    /// each unit whose divergence or cycles it read as it did. These hold for the whole run.
    fn of(entry: &Arc<Entry>, idx: &Index<'p>) -> Option<Self> {
        let reads = (entry.summaries.iter())
            .map(|r| Some((r.unit.resolve(idx)?, r.used)))
            .collect::<Option<_>>()?;
        for (u, d) in &entry.diverges {
            if idx.reach(u.resolve(idx)?) != *d {
                return None;
            }
        }
        for (a, b, d) in &entry.cycles {
            if idx.same_cycle(a.resolve(idx)?, b.resolve(idx)?) != *d {
                return None;
            }
        }
        let glue = (entry.glue.iter())
            .map(|g| idx.struct_decl(g.name()).map(|s| s.name.as_str()))
            .collect::<Option<_>>()?;
        let reached = (entry.reached.iter())
            .map(|u| u.resolve(idx))
            .collect::<Option<_>>()?;
        Some(Replayable {
            entry: Arc::clone(entry),
            reads,
            reached,
            glue,
        })
    }
}

/// Every instance check one run of the rounds ran or reused, in order, and the checks it could
/// have reused of units it did not check (`kept`), with its declarations' check (`decls`).
#[derive(Clone, Debug, Default)]
pub(in crate::check) struct Memo {
    pub(in crate::check) entries: Vec<Arc<Entry>>,
    /// The reusable checks of an earlier run (`Memo::reusable`) of units this run has no
    /// instance of, and, where it checked some units only (`check::report_reach`), those of the
    /// others that it did not reuse: still keyed by an unchanged declaration and environment, so
    /// a later run may reuse them. No read of this run.
    pub(in crate::check) kept: Vec<Arc<Entry>>,
    /// Whether the program had no expansive type use: every type query depends on it.
    pub(in crate::check) finite: bool,
    /// The run's declarations' check; `None` before it ran.
    pub(in crate::check) decls: Option<Arc<DeclMemo>>,
    /// What the run derived from its program's syntax alone.
    pub(in crate::check) skeleton: Option<Skeleton>,
}

/// What a check derives from its program's syntax alone, which `syntax::fill_values` never
/// changes: liveness (`Liveness`), W-Type's expansive uses and the divergence call graph. A run over the program filled
/// with other values (`Prior::Filled`) takes it from the run before.
#[derive(Clone, Debug)]
pub(in crate::check) struct Skeleton {
    pub(in crate::check) live: Arc<Liveness>,
    pub(in crate::check) expansive: Arc<[ExpansiveUse]>,
    /// The divergence call graph's decisions, once a check read them.
    pub(in crate::check) divergence: Option<Arc<Divergence>>,
}

/// A run's declarations' check (`Checker::check_declarations`), which a run over the same
/// program filled with other values (`Prior::Filled`) replays instead of running
/// (`Checker::replay_declarations`): it reads the declarations, the syntax of bodies and the
/// `const`s' evaluations, and a value written into a body changes neither of the first two
/// (`refilled`). What it left the instance checks is here too: the drop-glue memo its ghost
/// checks filled before any summary was published.
#[derive(Debug)]
pub(in crate::check) struct DeclMemo {
    /// Its diagnostics in order, but those of each `const`'s evaluation (R-Comptime), the only
    /// ones reading a value, which are reported again in their places (`evals`).
    pub(in crate::check) diags: Vec<Diag>,
    pub(in crate::check) evals: Vec<EvalPlace>,
    /// Where a name is declared a second time (W-Name).
    pub(in crate::check) twice: HashSet<Span>,
    /// `main`'s and the tests' roots (`check_root`); `None` when a name is declared twice.
    pub(in crate::check) roots: Option<Vec<String>>,
    /// The drop-glue memo as the check left it, by struct name in order (`View::glue_memo`).
    pub(in crate::check) glue: Vec<(String, Option<GlueRegions>)>,
}

/// Where a declarations' check reports a `const`'s evaluation, if it does: before
/// `DeclMemo::diags[before]`, for the `const` at position `konst` of `Program::consts`.
#[derive(Clone, Copy, Debug)]
pub(in crate::check) struct EvalPlace {
    pub(in crate::check) before: usize,
    pub(in crate::check) konst: usize,
}

/// What an earlier report checked (`check::report`): a check of the program at hand reuses
/// those of its instance checks whose key is unchanged.
#[derive(Clone, Copy)]
pub enum Prior<'a> {
    /// Another program.
    Program(&'a Program),
    /// The program at hand as `syntax::fill_values` filled it with this table: the same but
    /// for the values it wrote.
    Filled(&'a ConstTable),
}

/// What a run may reuse of an earlier one (`Memo::reusable`).
#[derive(Default)]
pub(in crate::check) struct Reuse<'p> {
    /// The checks of the units whose declaration, body included, and environment are
    /// unchanged, by unit.
    entries: HashMap<Unit<'p>, Vec<Arc<Entry>>>,
    /// Those of them that may replay in this run, by unit, in the same order.
    replayable: HashMap<Unit<'p>, Vec<Rc<Replayable<'p>>>>,
    /// The earlier run's declarations' check, when this run's program is its own filled with
    /// other values that no declaration reads (`refilled`).
    pub(in crate::check) decls: Option<Arc<DeclMemo>>,
}

impl<'p> Reuse<'p> {
    /// The first check of `unit` that would read now what it read, its bounds settled where they
    /// were, each summary as `view` publishes it and the drop-glue memo stepping through the same
    /// states (`View::replay`), which leaves `view`'s memo as that check left it.
    pub(in crate::check) fn replay(
        &self,
        unit: Unit<'p>,
        view: &mut View<'p>,
    ) -> Option<Rc<Replayable<'p>>> {
        let replays = |e: &&Rc<Replayable<'p>>| {
            let units = e.reads.iter().map(|&(u, _)| u);
            view.floor(unit) == e.entry.floor
                && view.replay(units.zip(&e.entry.summaries), &e.entry.glue, &e.glue)
        };
        let found = (self.replayable.get(&unit).into_iter().flatten()).find(replays);
        found.map(Rc::clone)
    }

    /// Whether `replay` may find a check of `unit`.
    pub(in crate::check) fn has(&self, unit: Unit<'p>) -> bool {
        self.replayable.get(&unit).is_some_and(|r| !r.is_empty())
    }

    /// The checks of the units `view` has no instance of, which a run keeps for a later one.
    pub(in crate::check) fn unchecked(self, view: &View<'p>) -> Vec<Arc<Entry>> {
        (self.entries.into_iter())
            .filter(|(u, _)| view.instance_of(*u).is_none())
            .flat_map(|(_, es)| es)
            .collect()
    }

    /// The checks that are none of `entries`, those a run ran or reused.
    pub(in crate::check) fn unused(self, entries: &[Arc<Entry>]) -> Vec<Arc<Entry>> {
        let used: FxSet<*const Entry> = entries.iter().map(Arc::as_ptr).collect();
        (self.entries.into_values().flatten())
            .filter(|e| !used.contains(&Arc::as_ptr(e)))
            .collect()
    }
}

impl Memo {
    /// What a run over `idx`'s program may reuse of `self`, a run over `prior`: the checks of
    /// units whose declaration and environment are unchanged (`reusable`, `refilled`), and the
    /// declarations' check where only values in bodies changed.
    pub(in crate::check) fn reusable<'p>(self, prior: Prior, idx: &Index<'p>) -> Reuse<'p> {
        if self.finite != idx.finite() {
            return Reuse::default();
        }
        let mut reuse = Reuse::default();
        let unchanged = match prior {
            Prior::Program(old) => reusable(old, idx.program()),
            Prior::Filled(old) => match refilled(old, idx.program()) {
                Some(units) => {
                    reuse.decls = self.decls;
                    units
                }
                None => return reuse,
            },
        };
        for e in self.entries.into_iter().chain(self.kept) {
            if unchanged.contains(&e.unit)
                && let Some(u) = e.unit.resolve(idx)
            {
                if let Some(r) = Replayable::of(&e, idx) {
                    reuse.replayable.entry(u).or_default().push(Rc::new(r));
                }
                reuse.entries.entry(u).or_default().push(e);
            }
        }
        reuse
    }

    /// Per instance, what its checks read: the instances whose summaries they read, every unit
    /// the divergence call graph of `idx` (this run's program) runs from a unit whose
    /// divergence they read, the structs whose drop bodies' ghost atoms they took from the
    /// round's memo (a function's `get` atoms changing clears that memo, `Driver::publish`), and
    /// the `const`s whose values its item names (its initialiser reads what decides them).
    pub(in crate::check) fn reads(&self, idx: &Index) -> BTreeMap<UnitName, BTreeSet<Read>> {
        let mut consts: HashMap<ItemId, BTreeSet<&str>> = HashMap::new();
        for r in
            (idx.program().const_refs.iter()).filter(|r| idx.const_decl(r.name.as_str()).is_some())
        {
            consts.entry(r.item).or_default().insert(&r.name);
        }
        let calls: HashMap<UnitName, Vec<UnitName>> = (idx.calls().into_iter())
            .map(|(u, s)| (UnitName::of(u), s.into_iter().map(UnitName::of).collect()))
            .collect();
        let runs = |u: &UnitName| {
            let mut seen = BTreeSet::from([u]);
            let mut work = vec![u];
            while let Some(v) = work.pop() {
                for w in calls.get(v).into_iter().flatten() {
                    if seen.insert(w) {
                        work.push(w);
                    }
                }
            }
            seen.into_iter()
                .map(|u| Read::Unit(u.clone()))
                .collect::<Vec<_>>()
        };
        let mut out: BTreeMap<UnitName, BTreeSet<Read>> = BTreeMap::new();
        for e in &self.entries {
            let glue = e.glue.iter().map(|g| match g {
                GlueRead::Cached(n, _) | GlueRead::Start(n) | GlueRead::End(n, _) => {
                    Read::Ghost(n.clone())
                }
            });
            let named = e.unit.item(idx).and_then(|i| consts.get(&i));
            let named = (named.into_iter().flatten()).map(|c| UnitName::Const(c.to_string()));
            let read = (e.summaries.iter().map(|r| Read::Unit((*r.unit).clone())))
                .chain(e.diverges.iter().flat_map(|(u, _)| runs(u)))
                .chain(e.cycles.iter().flat_map(|(_, b, _)| runs(b)))
                .chain(glue)
                .chain(named.map(Read::Unit));
            out.entry((*e.unit).clone()).or_default().extend(read);
        }
        out
    }
}

/// The units of `new` whose check may reuse one of `old`: those whose declaration, body
/// included, is unchanged and in its place and whose check reads no declaration the edit
/// changed (`edit`, `readers`); none when the declarations are spelled otherwise.
fn reusable(old: &Program, new: &Program) -> FxSet<UnitName> {
    let mut out = FxSet::default();
    let (was, now) = (Spelled::of(old), Spelled::of(new));
    let Some(changed) = edit(old, new, &was, &now) else {
        return out;
    };
    let readers = readers(new, &changed.names);
    let same_bodies = |a: &Span| was.bodies.get(&a.item) == now.bodies.get(&a.item);
    let kept = |u: UnitName| {
        let moved = matches!(&u, UnitName::Handler(h) if changed.moved.contains(h.as_str()));
        (!moved && !readers.contains(&u)).then_some(u)
    };
    let paired = &changed.paired;
    out.extend(
        (paired.fns.iter())
            .filter(|(x, y)| same_fn_unit(x, y) && same_bodies(&x.span))
            .filter_map(|(x, _)| kept(UnitName::Fn(x.name.clone()))),
    );
    out.extend(
        (paired.externs.iter())
            .filter(|(x, y)| x == y && same_bodies(&x.span))
            .filter_map(|(x, _)| kept(UnitName::Extern(x.name.clone()))),
    );
    out.extend(
        (paired.handlers.iter())
            .filter(|(x, y)| x == y && same_bodies(&x.span))
            .filter_map(|(x, _)| kept(UnitName::Handler(x.name.clone()))),
    );
    // A trait bound's clauses are derived from the declarations alone (`derive_canon_bounds`).
    out.extend(
        (paired.canon_bounds.iter())
            .filter(|(x, y)| x == y)
            .filter_map(|(x, _)| kept(UnitName::Handler(x.name.clone()))),
    );
    out.extend(
        (new.structs.iter())
            .filter(|s| s.drop.is_some())
            .filter_map(|s| kept(UnitName::Drop(s.name.clone()))),
    );
    // A `const`'s initialiser check reads nothing of its value.
    out.extend(
        (paired.consts.iter())
            .filter(|(x, y)| (x.span, &x.body) == (y.span, &y.body) && same_bodies(&x.span))
            .filter_map(|(x, _)| kept(UnitName::Const(x.name.clone()))),
    );
    out
}

/// The units of `prog` whose check may read a declaration of a name in `changed`: those whose
/// item's canonical text (`print::item_text`, which spells every name the item refers to, as
/// `tests/roundtrip.rs` holds) writes a word of one, transitively through the items whose
/// declaration does (a function's body is no declaration; any other item's whole text is). A
/// drop body is its struct's: `Drop(S)` stands for any struct `S` that names one. Library code
/// (the prelude and std's modules) names no item of the program's own but its effects, which
/// an item generic in rows is copied at (`rows::instantiate`) and whose ops a generic handler's
/// instance declares, so a library text writing a word only the program's own items other
/// than effects declare writes a local, a field or an op of its own.
fn readers(prog: &Program, changed: &FxSet<&str>) -> FxSet<UnitName> {
    let mut out = FxSet::default();
    if changed.is_empty() {
        return out;
    }
    let items: Vec<ItemRef> = (prog.items())
        .chain(prog.canon_bounds.iter().map(ItemRef::Handler))
        .collect();
    let std_files: FxSet<FileId> = prog.std_files.iter().copied().collect();
    let library = |i: ItemRef| {
        let file = i.span().file;
        file == FileId::Prelude || std_files.contains(&file)
    };
    let (theirs_at, own_at): (Vec<usize>, Vec<usize>) =
        (0..items.len()).partition(|&i| library(items[i]));
    let theirs: FxSet<&str> = (theirs_at.iter().map(|&i| items[i]))
        .chain(prog.effects.iter().map(ItemRef::Effect))
        .flat_map(declared)
        .flat_map(words)
        .collect();
    let own_texts = texts(&items, &own_at);
    let own = index(&own_texts, &own_at);
    // Library code is printed only once a word it may write changed: most edits change none.
    let (lib_texts, lib) = (OnceCell::new(), OnceCell::new());
    let mut heads: Vec<Option<String>> = vec![None; items.len()];
    let mut reads = vec![false; items.len()];
    let mut declares = vec![false; items.len()];
    // A name of several words (`canon E`) is looked for by each.
    let mut seen: FxSet<&str> = changed.iter().flat_map(|n| words(n)).collect();
    let mut work: Vec<&str> = seen.iter().copied().collect();
    while let Some(w) = work.pop() {
        let found = own.get(w).map_or(&[][..], Vec::as_slice);
        let found_lib = match theirs.contains(w) {
            true => lib
                .get_or_init(|| {
                    index(
                        lib_texts.get_or_init(|| texts(&items, &theirs_at)),
                        &theirs_at,
                    )
                })
                .get(w)
                .map_or(&[][..], Vec::as_slice),
            false => &[],
        };
        for &i in found.iter().chain(found_lib) {
            reads[i] = true;
            let in_decl = match items[i] {
                ItemRef::Fn(f) => {
                    let text =
                        heads[i].get_or_insert_with(|| print::item_text(ItemRef::Fn(&head(f))));
                    words(text).any(|t| t == w)
                }
                _ => true,
            };
            if in_decl && !std::mem::replace(&mut declares[i], true) {
                work.extend(
                    declared(items[i])
                        .flat_map(words)
                        .filter(|d| seen.insert(d)),
                );
            }
        }
    }
    for (i, _) in reads.iter().enumerate().filter(|(_, r)| **r) {
        out.extend(match items[i] {
            ItemRef::Fn(f) => Some(UnitName::Fn(f.name.clone())),
            ItemRef::Extern(x) => Some(UnitName::Extern(x.name.clone())),
            ItemRef::Handler(h) => Some(UnitName::Handler(h.name.clone())),
            ItemRef::Struct(s) => Some(UnitName::Drop(s.name.clone())),
            ItemRef::Const(c) => Some(UnitName::Const(c.name.clone())),
            ItemRef::Effect(_) | ItemRef::Limit(_) | ItemRef::Enum(_) | ItemRef::Canon(_) => None,
        });
    }
    out
}

/// The canonical texts of `items` at the positions `at`.
fn texts(items: &[ItemRef], at: &[usize]) -> Vec<String> {
    at.iter().map(|&i| print::item_text(items[i])).collect()
}

/// Each word of `texts` (those of the items at `at`) to the items writing it.
fn index<'t>(texts: &'t [String], at: &[usize]) -> FxMap<&'t str, Vec<usize>> {
    let mut by_word: FxMap<&str, Vec<usize>> = FxMap::default();
    for (t, &i) in texts.iter().zip(at) {
        for w in words(t) {
            let items = by_word.entry(w).or_default();
            if items.last() != Some(&i) {
                items.push(i);
            }
        }
    }
    by_word
}

/// Function `f`'s declaration without its body.
fn head(f: &FnDecl) -> FnDecl {
    let FnDecl {
        public,
        evaluable,
        is_unsafe,
        export,
        test,
        inline: _,
        name,
        caps,
        params,
        ret,
        ret_span,
        limit: bound,
        limit_span: bound_span,
        requires,
        ensures,
        body,
        span,
        tparams,
    } = f;
    FnDecl {
        public: *public,
        evaluable: *evaluable,
        is_unsafe: *is_unsafe,
        export: export.clone(),
        test: *test,
        inline: None,
        name: name.clone(),
        caps: caps.clone(),
        params: params.clone(),
        ret: ret.clone(),
        ret_span: *ret_span,
        limit: bound.clone(),
        limit_span: *bound_span,
        requires: requires.clone(),
        ensures: ensures.clone(),
        body: Block {
            stmts: Vec::new(),
            tail: None,
            span: body.span,
            end: body.end,
            id: body.id,
        },
        span: *span,
        tparams: tparams.clone(),
    }
}

/// The words `text` writes, in order: its identifiers and keywords.
fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
}

/// The names an item declares, by which other items reach it: an effect's ops, an enum's
/// variants, a handler's effect (`foreign_handler` finds a handler by it) and a `canon`'s
/// effect and handler besides its name.
fn declared<'p>(i: ItemRef<'p>) -> impl Iterator<Item = &'p str> {
    let (ops, variants, attached): (&[OpDecl], &[VariantDecl], [Option<&str>; 2]) = match i {
        ItemRef::Effect(e) => (&e.ops, &[], [None, None]),
        ItemRef::Enum(e) => (&[], &e.variants, [None, None]),
        ItemRef::Handler(h) => (&[], &[], [Some(&h.effect), None]),
        ItemRef::Canon(c) => (&[], &[], [Some(&c.effect), Some(&c.handler)]),
        ItemRef::Limit(_)
        | ItemRef::Struct(_)
        | ItemRef::Fn(_)
        | ItemRef::Extern(_)
        | ItemRef::Const(_) => (&[], &[], [None, None]),
    };
    (i.name().into_iter())
        .chain(ops.iter().map(|o| o.name.as_str()))
        .chain(variants.iter().map(|v| v.name.as_str()))
        .chain(attached.into_iter().flatten())
}

/// The units of `new` whose check may reuse one of `new` as filled with `old` instead of its
/// own values (`Prior::Filled`): those whose bodies have no differing value written; `None` if
/// a value written into a declaration differs, when no check and not the declarations' may be
/// reused. A written value is what `syntax::fill_values` writes for the reference's role.
fn refilled(old: &ConstTable, new: &Program) -> Option<FxSet<UnitName>> {
    let now: HashMap<&str, &ConstEval> = (new.consts.iter())
        .map(|c| (c.name.as_str(), &c.eval))
        .collect();
    let changed: Vec<&ConstRef> = (new.const_refs.iter())
        .filter(|r| {
            let was = old.get(&r.name).and_then(ConstEval::value);
            let is = now.get(r.name.as_str()).and_then(|e| e.value());
            match r.role {
                ConstRole::Value => was != is,
                ConstRole::Len => was.and_then(|v| v.as_len()) != is.and_then(|v| v.as_len()),
                ConstRole::Fact => was.and_then(|v| v.as_int()) != is.and_then(|v| v.as_int()),
            }
        })
        .collect();
    let bodies = Bodies::of(new, changed.iter().map(|r| r.item).collect());
    let mut dirty = HashSet::new();
    for r in changed {
        match bodies.site(r.item, r.span) {
            Site::Decl => return None,
            Site::Body => dirty.insert(r.item),
        };
    }
    let keep = |s: &Span| !dirty.contains(&s.item);
    let fns = (new.fns.iter()).filter(|f| keep(&f.span));
    let externs = (new.externs.iter()).filter(|x| keep(&x.span));
    // A trait bound's clauses hold no value: they change only with a declaration.
    let handlers = (new.handlers.iter())
        .filter(|h| keep(&h.span))
        .chain(&new.canon_bounds);
    let consts = (new.consts.iter()).filter(|c| keep(&c.span));
    let drops = (new.structs.iter()).filter(|s| s.drop.is_some());
    let units = (fns.map(|f| UnitName::Fn(f.name.clone())))
        .chain(externs.map(|x| UnitName::Extern(x.name.clone())))
        .chain(handlers.map(|h| UnitName::Handler(h.name.clone())))
        .chain(drops.map(|s| UnitName::Drop(s.name.clone())))
        .chain(consts.map(|c| UnitName::Const(c.name.clone())))
        .collect();
    Some(units)
}

/// Where a span of an item is: in its declaration, or in a function, extern, clause, `finally`
/// or initialiser body.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Site {
    Decl,
    Body,
}

/// The function, extern, clause, `finally` and initialiser bodies of some items, by item.
struct Bodies(HashMap<ItemId, Vec<Span>>);

impl Bodies {
    /// The bodies of `prog`'s items in `items`.
    fn of(prog: &Program, items: HashSet<ItemId>) -> Bodies {
        let mut out: HashMap<ItemId, Vec<Span>> = HashMap::new();
        if items.is_empty() {
            return Bodies(out);
        }
        let handlers = (prog.handlers.iter())
            .flat_map(|h| (h.clauses.iter().map(|c| &c.body)).chain(&h.finally));
        for b in (prog.fns.iter().map(|f| &f.body))
            .chain(prog.externs.iter().filter_map(|x| x.body.as_ref()))
            .chain(handlers)
            .chain(prog.consts.iter().map(|c| &c.body))
            .filter(|b| items.contains(&b.span.item))
        {
            out.entry(b.span.item).or_default().push(b.span);
        }
        Bodies(out)
    }

    /// Where `s`, a span of item `item`, is.
    fn site(&self, item: ItemId, s: Span) -> Site {
        let inside = |b: &Span| b.file == s.file && b.lo <= s.lo && s.hi <= b.hi;
        match (self.0.get(&item).into_iter().flatten()).any(inside) {
            true => Site::Body,
            false => Site::Decl,
        }
    }
}

/// Where a program spells a byte length with a `const` (`ConstRole::Len`), by item, in parse
/// order, by `Site`. `Len` compares by value (`Array[N] u8` equals `Array[4] u8` while `N` is 4) but
/// a message prints the spelling, so two programs equal but here have checks that print
/// differently.
#[derive(Default)]
struct Spelled<'p> {
    decls: HashMap<ItemId, Vec<(&'p str, Span)>>,
    bodies: HashMap<ItemId, Vec<(&'p str, Span)>>,
}

impl<'p> Spelled<'p> {
    fn of(prog: &'p Program) -> Spelled<'p> {
        let mut out = Spelled::default();
        let lens: Vec<&ConstRef> = (prog.const_refs.iter())
            .filter(|r| r.role == ConstRole::Len)
            .collect();
        let bodies = Bodies::of(prog, lens.iter().map(|r| r.item).collect());
        for r in lens {
            let map = match bodies.site(r.item, r.span) {
                Site::Body => &mut out.bodies,
                Site::Decl => &mut out.decls,
            };
            map.entry(r.item).or_default().push((&r.name, r.span));
        }
        out
    }
}

/// What the edit of `old` into `new` did to its declarations (`edit`).
pub(in crate::check) fn declarations_edit(old: &Program, new: &Program) -> DeclEdit {
    match edit(old, new, &Spelled::of(old), &Spelled::of(new)) {
        Some(c) if c.names.is_empty() && c.moved.is_empty() => DeclEdit::Same,
        Some(_) => DeclEdit::InPlace,
        None => DeclEdit::Whole,
    }
}

/// The declarations an edit changed (`changed`).
struct Changed<'p> {
    /// Their names (`declared`): each check reading one is checked again (`readers`).
    names: FxSet<&'p str>,
    /// The handlers of the `canon`s whose spans alone moved: only a handler's own check reads
    /// its `canon`s' spans (`check_canon_conformance`, `canon_glue`), so it alone is checked
    /// again.
    moved: FxSet<&'p str>,
    /// The items of either program not in their place in the other (added, removed, or of
    /// another `ItemId`), by `ItemId`.
    away: FxSet<ItemId>,
    /// The units' items of `old` and `new` paired by file and name, which `reusable` reads.
    paired: Paired<'p>,
}

/// Each unit's item of an old program with the new one's of its file and name (`changed`).
#[derive(Default)]
struct Paired<'p> {
    fns: Vec<(&'p FnDecl, &'p FnDecl)>,
    externs: Vec<(&'p ExternDecl, &'p ExternDecl)>,
    handlers: Vec<(&'p HandlerDecl, &'p HandlerDecl)>,
    canon_bounds: Vec<(&'p HandlerDecl, &'p HandlerDecl)>,
    consts: Vec<(&'p ConstDecl, &'p ConstDecl)>,
}

/// The declarations the edit of `old` into `new` changed (`changed`); `None` when it also
/// spelled a length in the declaration of an item in its place otherwise (`old` spelled `was`,
/// `new` `now`).
fn edit<'p>(
    old: &'p Program,
    new: &'p Program,
    was: &Spelled,
    now: &Spelled,
) -> Option<Changed<'p>> {
    let changed = changed(old, new)?;
    let placed = |id: &&ItemId| !changed.away.contains(*id);
    let same = (was.decls.iter()).all(|(id, v)| !placed(&id) || now.decls.get(id) == Some(v))
        && (now.decls.keys().filter(placed)).all(|id| was.decls.contains_key(id));
    same.then_some(changed)
}

/// The declarations two programs differ in, by name (`declared`): each item of `new` paired
/// with `old`'s of the same name in the same file (a `canon` by its effect, arguments and
/// handler) and compared as a declaration: but for function, extern, clause, `finally` and
/// `const` initialiser bodies (and a `const`'s value), and so for where the spans of items
/// holding a body end. Drop bodies are declarations: ghost checks read every one
/// (`GlueRegions`). So is what a `with` reads of its handler's clause bodies' syntax
/// (`walk::with_syntax`). An item added or removed, or paired at another `ItemId` (so every
/// span of it reads otherwise), changes the names it declares. `None` when one file of either
/// declares a name twice in one list, the interfaces, the absent functions or the packages
/// differ, or a name the prelude declares changed, which checks read without naming it.
fn changed<'p>(old: &'p Program, new: &'p Program) -> Option<Changed<'p>> {
    let mut out: FxSet<&'p str> = FxSet::default();
    let mut moved: FxSet<&'p str> = FxSet::default();
    let mut away: FxSet<ItemId> = FxSet::default();
    let Program {
        // What a `use` loads is compared as the items it adds.
        uses: _,
        std_files: _,
        implicit_files: _,
        packages,
        effects,
        limits: bounds,
        structs,
        enums,
        fns: f,
        externs: x,
        handlers: h,
        consts: c,
        canons,
        canon_bounds,
        const_refs: _,
        unsafes: _,
        unsafe_panics,
        items: _,
        interfaces,
        absent,
        // What the item lists above leave out of the std the program loads.
        unreached: _,
    } = old;
    let mut differ = |a: Option<ItemRef<'p>>, b: Option<ItemRef<'p>>, same: bool| match (a, b) {
        (Some(a), Some(b)) if a.span().item == b.span().item => {
            if !same {
                out.extend(declared(a).chain(declared(b)));
            }
        }
        (a, b) => {
            away.extend(a.into_iter().chain(b).map(|i| i.span().item));
            out.extend(a.into_iter().chain(b).flat_map(declared));
        }
    };
    let mut paired = Paired::default();
    let named = |s: Span, n: &'p str| (s.file, n);
    let placed = [
        pair(
            effects,
            &new.effects,
            |e| named(e.span, &e.name),
            |a, b| {
                let same = both(a, b, same_effect);
                differ(a.map(ItemRef::Effect), b.map(ItemRef::Effect), same)
            },
        ),
        pair(
            bounds,
            &new.limits,
            |d| named(d.span, &d.name),
            |a, b| {
                let same = both(a, b, |a, b| a == b);
                differ(a.map(ItemRef::Limit), b.map(ItemRef::Limit), same)
            },
        ),
        pair(
            structs,
            &new.structs,
            |s| named(s.span, &s.name),
            |a, b| {
                let same = both(a, b, |a, b| a == b);
                differ(a.map(ItemRef::Struct), b.map(ItemRef::Struct), same)
            },
        ),
        pair(
            enums,
            &new.enums,
            |e| named(e.span, &e.name),
            |a, b| {
                let same = both(a, b, |a, b| a == b);
                differ(a.map(ItemRef::Enum), b.map(ItemRef::Enum), same)
            },
        ),
        pair(
            f,
            &new.fns,
            |d| named(d.span, &d.name),
            |a, b| {
                paired.fns.extend(a.zip(b));
                let same = both(a, b, same_fn);
                differ(a.map(ItemRef::Fn), b.map(ItemRef::Fn), same)
            },
        ),
        pair(
            x,
            &new.externs,
            |d| named(d.span, &d.name),
            |a, b| {
                paired.externs.extend(a.zip(b));
                let same = both(a, b, same_extern);
                differ(a.map(ItemRef::Extern), b.map(ItemRef::Extern), same)
            },
        ),
        pair(
            h,
            &new.handlers,
            |d| named(d.span, &d.name),
            |a, b| {
                paired.handlers.extend(a.zip(b));
                let same = both(a, b, |a, b| {
                    same_handler(a, b)
                        && (walk::canon_needs_check(a) == walk::canon_needs_check(b)
                            || !new.canons.iter().any(|c| c.handler == b.name))
                });
                differ(a.map(ItemRef::Handler), b.map(ItemRef::Handler), same)
            },
        ),
        pair(
            canon_bounds,
            &new.canon_bounds,
            |d| named(d.span, &d.name),
            |a, b| {
                paired.canon_bounds.extend(a.zip(b));
                let same = both(a, b, |a, b| a == b);
                differ(a.map(ItemRef::Handler), b.map(ItemRef::Handler), same)
            },
        ),
        pair(
            c,
            &new.consts,
            |d| named(d.span, &d.name),
            |a, b| {
                paired.consts.extend(a.zip(b));
                let same = both(a, b, same_const);
                differ(a.map(ItemRef::Const), b.map(ItemRef::Const), same)
            },
        ),
        pair(canons, &new.canons, CanonKey, |a, b| {
            if let (Some(a), Some(b)) = (a, b)
                && (a.span, a.handler_span) != (b.span, b.handler_span)
            {
                moved.insert(&b.handler);
            }
            let same = both(a, b, same_canon);
            differ(a.map(ItemRef::Canon), b.map(ItemRef::Canon), same)
        }),
    ];
    if placed.contains(&false)
        || (interfaces, absent, packages) != (&new.interfaces, &new.absent, &new.packages)
        // Read by a function's own check and by its callers', off no declaration of theirs.
        || *unsafe_panics != new.unsafe_panics
    {
        return None;
    }
    let prelude = (new.items()).filter(|i| i.span().file == FileId::Prelude);
    if prelude.flat_map(declared).any(|n| out.contains(n)) {
        return None;
    }
    Some(Changed {
        names: out,
        moved,
        away,
        paired,
    })
}

/// What a `canon` is paired by (`changed`): its file, effect, argument types and handler,
/// compared and hashed in place.
#[derive(Clone, Copy)]
struct CanonKey<'p>(&'p CanonDecl);

impl PartialEq for CanonKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = (self.0, other.0);
        (a.span.file, &a.effect, &a.handler) == (b.span.file, &b.effect, &b.handler)
            && pairs(&a.targs, &b.targs, |(x, _), (y, _)| x == y)
    }
}

impl Eq for CanonKey<'_> {}

impl std::hash::Hash for CanonKey<'_> {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        let c = self.0;
        (c.span.file, &c.effect, &c.handler, c.targs.len()).hash(h);
        c.targs.iter().for_each(|(t, _)| t.hash(h));
    }
}

/// Whether `a` and `b` are both items and `same` holds of them.
fn both<T>(a: Option<&T>, b: Option<&T>, same: impl Fn(&T, &T) -> bool) -> bool {
    matches!((a, b), (Some(a), Some(b)) if same(a, b))
}

/// Pairs the items of `old` and `new`, two lists of one kind, by `key`, the file and name each
/// is declared by: `each` sees every pair and every item of either without one (those at one
/// position while the keys agree, then the rest by key). `false` when an item past those holds
/// a key another item of its list holds.
fn pair<'p, T, K: std::hash::Hash + Eq>(
    old: &'p [T],
    new: &'p [T],
    key: impl Fn(&'p T) -> K,
    mut each: impl FnMut(Option<&'p T>, Option<&'p T>),
) -> bool {
    let at = (old.iter().zip(new))
        .take_while(|(x, y)| key(x) == key(y))
        .count();
    for (x, y) in old[..at].iter().zip(&new[..at]) {
        each(Some(x), Some(y));
    }
    if at == old.len() && at == new.len() {
        return true;
    }
    // The keys both lists hold at one position, which no item past them may hold again.
    let mut seen: FxSet<K> = new[..at].iter().map(&key).collect();
    let mut was: FxMap<K, &T> = FxMap::default();
    for x in &old[at..] {
        let k = key(x);
        if seen.contains(&k) || was.insert(k, x).is_some() {
            return false;
        }
    }
    for y in &new[at..] {
        let k = key(y);
        let x = was.remove(&k);
        if !seen.insert(k) {
            return false;
        }
        each(x, Some(y));
    }
    for x in &old[at..] {
        if let Some(x) = was.remove(&key(x)) {
            each(Some(x), None);
        }
    }
    true
}

/// Whether two lists are as long and `f` holds of each pair.
fn pairs<'p, T>(a: &'p [T], b: &'p [T], mut f: impl FnMut(&'p T, &'p T) -> bool) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| f(x, y))
}

/// Whether two effects declare alike. Their spans are left out: a trait's covers its provided
/// methods' bodies, and only the declarations' check reads it (`derive_canon_bounds` anchors
/// at its start).
fn same_effect(a: &EffectDecl, b: &EffectDecl) -> bool {
    let EffectDecl {
        name,
        parents,
        ops,
        span: _,
        tparams,
    } = a;
    (name, parents, ops, tparams) == (&b.name, &b.parents, &b.ops, &b.tparams)
}

/// Whether two `canon`s declare alike. Their own and handler spans are left out: a surface
/// `impl`'s cover its methods' bodies, and only the declarations' check and the handler's own
/// check read them, which `Changed::moved` reruns.
fn same_canon(a: &CanonDecl, b: &CanonDecl) -> bool {
    let CanonDecl {
        tparams,
        effect,
        effect_span,
        effect_args,
        handler,
        handler_span: _,
        targs,
        overrides,
        span: _,
    } = a;
    let named = |o: &[Override]| -> Vec<(String, String)> {
        (o.iter().map(|o| (o.provided.clone(), o.by.clone()))).collect()
    };
    (tparams, effect, effect_span, effect_args, handler, targs)
        == (
            &b.tparams,
            &b.effect,
            &b.effect_span,
            &b.effect_args,
            &b.handler,
            &b.targs,
        )
        && named(overrides) == named(&b.overrides)
}

/// Whether two functions declare alike. Their return and bound spans are left out: the whole
/// item where none is written, they end where the body does, and only the function's own
/// checks and the declarations' check, which reruns, read them.
fn same_fn(a: &FnDecl, b: &FnDecl) -> bool {
    let FnDecl {
        public,
        evaluable,
        is_unsafe,
        export,
        test,
        inline: _,
        name,
        caps,
        params,
        ret,
        ret_span: _,
        limit: bound,
        limit_span: _,
        requires,
        ensures,
        body: _,
        span: _,
        tparams,
    } = a;
    (public, evaluable, test, name, caps, params, ret)
        == (
            &b.public,
            &b.evaluable,
            &b.test,
            &b.name,
            &b.caps,
            &b.params,
            &b.ret,
        )
        && (bound, tparams, requires, ensures) == (&b.limit, &b.tparams, &b.requires, &b.ensures)
        && (is_unsafe, export) == (&b.is_unsafe, &b.export)
}

/// Whether two functions are the same unit: alike as declarations and in what `same_fn` leaves
/// out, but for an inline hint, which no check reads.
fn same_fn_unit(a: &FnDecl, b: &FnDecl) -> bool {
    same_fn(a, b)
        && (a.ret_span, a.limit_span, &a.body, a.span)
            == (b.ret_span, b.limit_span, &b.body, b.span)
}

fn same_extern(a: &ExternDecl, b: &ExternDecl) -> bool {
    let ExternDecl {
        abi,
        name,
        params,
        ret,
        ret_span: _,
        row,
        link,
        body,
        span: _,
    } = a;
    (abi, name, params, ret, row, link) == (&b.abi, &b.name, &b.params, &b.ret, &b.row, &b.link)
        // A body's presence is the declaration's (W-Link clause 2), its text the body's.
        && body.is_some() == b.body.is_some()
}

fn same_handler(a: &HandlerDecl, b: &HandlerDecl) -> bool {
    // A clause's spans and its parameters', which move with an earlier clause's body, are read
    // by its handler's own check and, muted, by a `with`'s `handler_sig`; the facts a `with`
    // reads are the summary's.
    let param = |a: &Param, b: &Param| {
        let Param {
            name,
            ty,
            held,
            keep,
            group,
            mutable,
            out,
            span: _,
            ty_span: _,
        } = a;
        (name, ty, held, keep, group, mutable, out)
            == (
                &b.name, &b.ty, &b.held, &b.keep, &b.group, &b.mutable, &b.out,
            )
    };
    let clauses = |a: &Clause, b: &Clause| {
        let Clause {
            kind,
            inline: _,
            op,
            params,
            cont,
            body: _,
            span: _,
        } = a;
        (kind, op, cont) == (&b.kind, &b.op, &b.cont) && pairs(params, &b.params, param)
    };
    let HandlerDecl {
        name,
        effect,
        caps,
        fields,
        attrs,
        clauses: cs,
        finally,
        finally_cap,
        span: _,
        open: _,
        foreign,
        tparams,
        effect_args,
    } = a;
    (name, effect, caps, fields, attrs, foreign)
        == (&b.name, &b.effect, &b.caps, &b.fields, &b.attrs, &b.foreign)
        && pairs(cs, &b.clauses, clauses)
        && walk::with_syntax(a) == walk::with_syntax(b)
        && finally.is_some() == b.finally.is_some()
        && (finally_cap, tparams, effect_args) == (&b.finally_cap, &b.tparams, &b.effect_args)
}

fn same_const(a: &ConstDecl, b: &ConstDecl) -> bool {
    // A `const`'s capabilities are implicit and span the item (`ConstDecl::caps`), which ends
    // where its initialiser does.
    let same_cap = |a: &CapParam, b: &CapParam| {
        let CapParam {
            name,
            effect,
            region,
            bound,
            span: _,
            binder,
            effect_args,
            reserve,
        } = a;
        (name, effect, region, bound, binder, effect_args, reserve)
            == (
                &b.name,
                &b.effect,
                &b.region,
                &b.bound,
                &b.binder,
                &b.effect_args,
                &b.reserve,
            )
    };
    let ConstDecl {
        public,
        name,
        ty,
        ty_span,
        caps,
        body: _,
        span: _,
        eval: _,
    } = a;
    (public, name, ty, ty_span) == (&b.public, &b.name, &b.ty, &b.ty_span)
        && pairs(caps, &b.caps, same_cap)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `pair` saw of two lists of `(file, name)` items: each call by the items' names, or
    /// `None` when it refused them.
    fn paired(
        old: &[(u32, &'static str)],
        new: &[(u32, &'static str)],
    ) -> Option<Vec<(Option<&'static str>, Option<&'static str>)>> {
        let mut seen = Vec::new();
        let key = |i: &(u32, &'static str)| (FileId::User(i.0), i.1);
        let each = |a: Option<&(u32, &'static str)>, b: Option<&(u32, &'static str)>| {
            seen.push((a.map(|i| i.1), b.map(|i| i.1)));
        };
        pair(old, new, key, each).then_some(seen)
    }

    /// Items pair by file and name: the prefix in place, then the rest by key, each added or
    /// removed one alone; a key held twice past the prefix, or again after it, pairs nothing.
    #[test]
    fn items_pair_by_file_and_name() {
        let (a, b, c) = ((1, "a"), (1, "b"), (1, "c"));
        let same = paired(&[a, b], &[a, b]);
        assert_eq!(
            same,
            Some(vec![(Some("a"), Some("a")), (Some("b"), Some("b"))])
        );
        let added = paired(&[a, c], &[a, b, c]);
        let added_pairs = vec![
            (Some("a"), Some("a")),
            (None, Some("b")),
            (Some("c"), Some("c")),
        ];
        assert_eq!(added, Some(added_pairs));
        let removed = paired(&[a, b, c], &[a, c]);
        let removed_pairs = vec![
            (Some("a"), Some("a")),
            (Some("c"), Some("c")),
            (Some("b"), None),
        ];
        assert_eq!(removed, Some(removed_pairs));
        let moved = paired(&[a, b], &[(2, "a"), b]);
        let moved_pairs = vec![(None, Some("a")), (Some("b"), Some("b")), (Some("a"), None)];
        assert_eq!(moved, Some(moved_pairs));
        assert_eq!(paired(&[a, b, b], &[a, c]), None);
        assert_eq!(paired(&[a, c], &[a, b, b]), None);
        assert_eq!(paired(&[a, c], &[a, b, a]), None);
        assert_eq!(paired(&[a, c, a], &[a, b]), None);
    }

    fn canon(file: u32, targs: &[(Ty, u32)]) -> CanonDecl {
        let at = |lo| Span {
            file: FileId::User(file),
            item: ItemId::FILE,
            lo,
            hi: lo + 1,
        };
        CanonDecl {
            tparams: Vec::new(),
            effect: "Eq".into(),
            effect_span: at(0),
            effect_args: Vec::new(),
            handler: "EqInt".into(),
            handler_span: at(1),
            targs: targs.iter().map(|(t, lo)| (t.clone(), at(*lo))).collect(),
            overrides: Vec::new(),
            span: at(targs.len() as u32),
        }
    }

    /// A `canon` is keyed by its file, effect, argument types and handler, never by where it
    /// is written: so it pairs with itself moved, and with no other.
    #[test]
    fn a_canon_is_keyed_by_what_it_declares() {
        let hash = |k: CanonKey| {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(&k, &mut h);
            std::hash::Hasher::finish(&h)
        };
        let int = canon(1, &[(Ty::Int, 5)]);
        let moved = canon(1, &[(Ty::Int, 9)]);
        assert!(CanonKey(&int) == CanonKey(&moved));
        assert_eq!(hash(CanonKey(&int)), hash(CanonKey(&moved)));
        for other in [
            canon(1, &[(Ty::Bool, 5)]),
            canon(2, &[(Ty::Int, 5)]),
            canon(1, &[(Ty::Int, 5), (Ty::Int, 6)]),
            canon(1, &[]),
        ] {
            assert!(CanonKey(&int) != CanonKey(&other), "{other:?}");
        }
        let mut handler = canon(1, &[(Ty::Int, 5)]);
        handler.handler = "EqOther".into();
        assert!(CanonKey(&int) != CanonKey(&handler));
        let mut effect = canon(1, &[(Ty::Int, 5)]);
        effect.effect = "Ord".into();
        assert!(CanonKey(&int) != CanonKey(&effect));
    }
}
