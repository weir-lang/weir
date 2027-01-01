//! Capability signatures and effects (edges, atoms, capture sets).

use super::*;
use carrier::Run;

/// Whether a `shield` entered at `shield` covers a capability bound at `level`.
pub(super) fn shields(shield: Option<Level>, level: Level) -> bool {
    shield.is_some_and(|s| level < s)
}

/// Loans on capability parameters (by uid in `loans`) as the caller sees them: by parameter
/// index; a callback's by its name, when `is_cb` says the name is a callback parameter.
pub(super) fn export_loans(
    loans: &Loans,
    cap_uids: &[usize],
    is_cb: impl Fn(&String) -> bool,
) -> Loans {
    let index = |u: &usize| cap_uids.iter().position(|c| c == u);
    Loans {
        caps: (loans.caps.iter())
            .filter_map(|(a, b, h)| Some((index(a)?, index(b)?, *h)))
            .collect(),
        calls: (loans.calls.iter())
            .filter(|(_, g, _)| match g {
                LoanSite::Callback(n) => is_cb(n),
                // A function's are its parameters' marks (`Marks::backed_loans`).
                LoanSite::Backing(_) => false,
            })
            .filter_map(|(a, g, h)| Some((index(a)?, g.clone(), *h)))
            .collect(),
    }
}

/// The edges cleanup admits: it cannot unwind (R-OnAbort).
pub(super) const NO_ABORT: Edges = Edges { a: false, s: true };

/// Only the A edge, or only the S edge: what a diagnostic looks for a site of.
pub(super) const ONLY_A: Edges = Edges { a: true, s: false };
pub(super) const ONLY_S: Edges = Edges { a: false, s: true };

/// Region identities no binder may take: they already mean something in every scope (`ct`, the
/// compile-time root's, as `heap` is the root's; systems.md §12.2; `foreign`, C's, §3.4).
pub(super) const RESERVED_REGIONS: [&str; 6] = [
    AMBIENT,
    HOME,
    prelude::HEAP,
    CALLER,
    prelude::CT,
    FOREIGN_REGION,
];
/// A `with`-nesting level in the checked function (the body is 0): where a capability or local
/// is bound, and an edge's target handler.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Level(i32);

impl Level {
    /// The level inside a `with` installed at this one.
    pub(super) fn inner(self) -> Level {
        Level(self.0 + 1)
    }
    pub(super) fn outer(self) -> Level {
        Level(self.0 - 1)
    }
    /// The `i`th level inside the function body (0 is the body's).
    pub(super) fn nth(i: usize) -> Level {
        Level(i32::try_from(i).expect("a nesting depth"))
    }
}

/// `outer`, `opaque`, or the nesting depth (`explain` output).
impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OUTER => f.write_str("outer"),
            BELOW_OUTER => f.write_str("below-outer"),
            OPAQUE => f.write_str("opaque"),
            Level(n) => write!(f, "{n}"),
        }
    }
}

/// Below every capability: a clause base under which no S edge is outer (R-Loan).
pub(super) const BELOW_OUTER: Level = Level(-2);

/// Any handler outside the current function (parameters and root), as an edge target.
pub(super) const OUTER: Level = Level(-1);

/// Level tag for atoms that come from clause rows; R-With never removes them.
pub(super) const OPAQUE: Level = Level(i32::MIN);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Eff {
    pub(super) aborts: VecSet<Level>,
    /// The levels of `aborts` whose A edge may be other than a cancellation: a `raise` or
    /// `fallible` op's, `abort(v)`'s. A `once` op's A edge is its clause's
    /// `cancel`, which a task's base catches when it is aimed at the task (R-Spawn clause 23).
    /// Read only through `raise_levels`, which meets it with `aborts`.
    pub(super) raises: VecSet<Level>,
    pub(super) susp: VecSet<Level>,
    /// A migration point that may move the running thread with every frame below (R-Migrate).
    pub(super) strict: bool,
    /// Instances, by uid, with an S edge here under a `strict` migrating handler: the
    /// continuation may resume on another thread. Past that `with` it moves nothing unless the
    /// clauses `migrate()` (`check_with`); a task it runs moves only itself (R-Held clause 8).
    pub(super) resumes: VecSet<usize>,
    pub(super) atoms: VecSet<(Atom, Level)>,
    /// Ghost `get⟨r⟩` atoms, by region name.
    pub(super) gets: BTreeSet<String>,
    /// Capability instances used, by uid (capture sets, R-NoReentry).
    pub(super) caps: VecSet<usize>,
    pub(super) diverge: bool,
    /// Callback parameters called: a boundary forbidding an edge narrows their envelopes
    /// instead (R-Envelope).
    pub(super) calls: VecSet<String>,
    /// (callback, capability parameter of its type, uid): the callback is called with the
    /// instance there; no uid, with one that code this one hands it to makes itself
    /// (`CallbackSummary::given`).
    pub(super) given: VecSet<(String, usize, Option<usize>)>,
    /// Instances, by uid, whose clauses this code may run, with their Δ_inst (R-NoReentry).
    pub(super) enters: VecSet<usize>,
    /// The `Alloc` instances, by uid, this code may run as an owner's backing (R-Owner clause
    /// 7): an allocation through or a release of an owner whose backing is in view, which a
    /// closure or child carries to where it runs (`crate::conform::Edge::Backing`).
    pub(super) backs: VecSet<usize>,
    /// Instances, by uid, whose suspending clauses this code may run: those it may suspend on,
    /// and their Δ_inst (R-FrameAlloc clause 8).
    pub(super) susp_on: VecSet<usize>,
    /// Instances, by uid, whose suspending clauses code run as cleanup on an abort (an
    /// `on_abort` guard, a crossed `finally`) may run: a `cancel` that unwinds through it
    /// re-enters the cancelling clause's instance (R-FrameAlloc clause 8).
    pub(super) cleanup_on: VecSet<usize>,
    /// (callback, capability parameter of its type, uid): the callback is handed the instance
    /// there and may suspend on it, as cleanup too, which only the closure its caller supplies
    /// says (`CallbackSummary::cleanup_on`).
    pub(super) cleanup_handed: VecSet<(String, usize, usize)>,
    /// Callback parameters called as cleanup on an abort: what the closure supplied for one may
    /// suspend on, a `cancel` re-enters (`CallbackSummary::in_cleanup`).
    pub(super) cleanup_calls: VecSet<String>,
    /// The edges of `aborts` and `susp`, by the instance and op they are taken through, which the
    /// levels of two capability parameters do not tell apart (R-Envelope clause 13).
    pub(super) takes: VecSet<Take>,
    /// Code handed to a suspending op whose edges only this code's caller, or the `with` of the
    /// handler it is in, can place (R-Envelope clause 13).
    pub(super) kept: VecSet<Kept>,
    /// Some point may be a scheduling point, where other tasks may run (R-Loan clause 7).
    pub(super) sched: bool,
    /// Instances, by uid, of which code this code runs may hold a loan at a scheduling point it
    /// reaches: an exclusive clause's receiver loan, or a clause's borrow of the state
    /// (`CapInfo::loan_reach`).
    pub(super) held: VecSet<usize>,
    pub(super) loans: Loans,
    /// Where each atom and edge first arose (diagnostics only).
    pub(super) sites: Sites,
    /// What each edge and flag depends on (R-Bound).
    pub(super) why: EffWhy,
}

/// The causes of each edge and flag of an `Eff`. Entries outlive what `without_level` removes;
/// lookups go through the `Eff`'s sets, and one that holds with nothing recorded is `Fixed`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct EffWhy {
    aborts: VecMap<Level, Fact>,
    susp: VecMap<Level, Fact>,
    strict: Fact,
    resumes: VecMap<usize, Fact>,
    sched: Fact,
    diverge: Fact,
    held: VecMap<usize, Fact>,
}

impl EffWhy {
    /// Joins `theirs` into `mine` if it holds in `o`; a held fact with no causes is `Fixed`.
    fn add(mine: &mut Fact, holds: bool, theirs: Fact, o_holds: bool) {
        if !o_holds {
            return;
        }
        if !holds {
            mine.clear();
        } else if mine.is_empty() {
            mine.insert(Cause::Fixed);
        }
        if theirs.is_empty() {
            mine.insert(Cause::Fixed);
        } else {
            mine.union(theirs);
        }
    }
    /// `add` for each key `o` holds.
    fn add_each<K: Ord + Copy>(
        mine: &mut VecMap<K, Fact>,
        has: &VecSet<K>,
        mut theirs: VecMap<K, Fact>,
        o_has: &VecSet<K>,
    ) {
        for &k in o_has {
            let t = theirs.get_mut(&k).map(std::mem::take).unwrap_or_default();
            Self::add(mine.or_insert_with(k, Fact::new), has.contains(&k), t, true);
        }
    }
}

/// The innermost expression that first contributed each atom and edge of an `Eff`, by span
/// (and by node for an A edge, whose message names its op or callee), and of each op an edge is
/// taken through. Entries outlive what `without_level` removes; lookups go through the `Eff`'s
/// sets.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Sites {
    atoms: VecMap<(Atom, Level), Span>,
    aborts: VecMap<Level, (Span, ExprId)>,
    susp: VecMap<Level, Span>,
    takes: VecMap<Take, Span>,
    diverge: Option<Span>,
}

impl Sites {
    fn join(&mut self, o: Sites) {
        self.atoms.first_wins(o.atoms);
        self.aborts.first_wins(o.aborts);
        self.susp.first_wins(o.susp);
        self.takes.first_wins(o.takes);
        self.diverge = self.diverge.or(o.diverge);
    }
}

/// Adds `from`'s elements to `into`, keeping the larger set's storage.
pub(super) fn union<T: Ord>(into: &mut BTreeSet<T>, mut from: BTreeSet<T>) {
    if from.is_empty() {
        return;
    }
    if into.len() < from.len() {
        std::mem::swap(into, &mut from);
    }
    into.extend(from);
}

/// Of which instances a loan taken through a capability is, where that capability is supplied
/// (R-Loan clause 12).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum LoanOf {
    /// A borrow of what one of its ops lent (`CapInfo::handed_lent`).
    Lent,
    /// The receiver a clause of it holds where code handed to its op runs (R-NoReentry): its
    /// own alone, since the clause hands no op argument on.
    Receiver,
    /// What is held of it where the backing of an owner runs, which its clauses may hand on:
    /// its own state or receiver, and those of all it was given (`CapInfo::lent`).
    Reach,
}

/// A loan as `Loans` records it. `any_mode`: it conflicts under a `shared` receiver too, a
/// `&mut` borrow, or a clause that runs a callback elsewhere than where it was performed or
/// under a lock (R-Loan, Mode; R-NoReentry clause 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Hold {
    pub(super) of: LoanOf,
    pub(super) any_mode: bool,
}

impl Hold {
    pub(super) fn new(of: LoanOf, any_mode: bool) -> Hold {
        Hold { of, any_mode }
    }
    /// As it is recorded where the backing of an owner runs: the clause holding a receiver may
    /// have been handed the owner beside the closure, so it is of all its clauses hold.
    pub(super) fn at_backing(self) -> Hold {
        Hold::new(LoanOf::Reach, self.any_mode)
    }
    /// The instances it is a loan of where `c` is supplied, each with its `excl` fact.
    pub(super) fn lent(self, c: &CapInfo) -> BTreeMap<usize, Fact> {
        match self.of {
            LoanOf::Lent => c.handed_lent(),
            LoanOf::Receiver => c.receiver(),
            LoanOf::Reach => CapInfo::lent(c),
        }
    }
    /// The rule that names a conflict with it.
    pub(super) fn rule(self) -> Rule {
        match self.of {
            LoanOf::Receiver => Rule::NoReentry,
            LoanOf::Lent | LoanOf::Reach => Rule::Loan,
        }
    }
    /// What it holds of the capability a message names next.
    pub(super) fn what(self) -> &'static str {
        match self.of {
            LoanOf::Lent => "a borrow of the state of",
            LoanOf::Receiver => "the receiver of",
            LoanOf::Reach => "a loan of the state of",
        }
    }
}

/// Receiver loans on capability parameters that meet another capability parameter or a
/// callback: only the caller can check them (R-Loan). By uid in an `Eff`, by capability
/// parameter index in an `InstSummary`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Loans {
    /// (loaned, entered): a loan of the first is held where the second may be entered, or the
    /// backing of an owner made over it, or one its op lent, runs.
    pub(super) caps: VecSet<(usize, usize, Hold)>,
    /// (loaned, site): a loan is held across a call of a callback or a backing's entry.
    pub(super) calls: VecSet<(usize, LoanSite, Hold)>,
}

impl Loans {
    pub(super) fn join(&mut self, o: Loans) {
        self.caps.union(o.caps);
        self.calls.union(o.calls);
    }
}

/// Where a loan in `Loans::calls` meets code its holder was handed and cannot see (R-Unseen
/// clause 1).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum LoanSite {
    /// A call of the callback parameter of this name.
    Callback(String),
    /// The backing of an owner the parameter of this name is, holds or borrows (R-Owner
    /// clause 8): an allocation through it or its release.
    Backing(String),
}

impl fmt::Display for LoanSite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoanSite::Callback(g) => write!(f, "calls of {g}"),
            // A method's receiver prints as `self` (`iface::nth`), as it reads back.
            LoanSite::Backing(x) if x == crate::syntax::SELF_PARAM => {
                f.write_str("the backing of self")
            }
            LoanSite::Backing(x) => write!(f, "the backing of {x}"),
        }
    }
}

/// What entering an instance enters and which loans it may then hold, each with why
/// (`Renaming::reach`).
pub(super) type ReachFn<'a> = &'a dyn Fn(usize) -> (Vec<usize>, Vec<(usize, Fact)>);

/// Why entering instance `z` may hold its receiver loan at a scheduling point: its clauses
/// reach one, which a `quiet` bound rules out (R-Loan clause 19).
pub(super) fn loan_quiet(z: usize) -> Fact {
    Fact::from([Cause::Cap(z, Narrowing::Attr(BoundAttr::Quiet))])
}

/// A renaming of an effect's levels, instance uids, regions and causes (`Eff::rename`): a level
/// or uid mapped to `None` is dropped, and so is an edge or flag whose causes map to none.
pub(super) struct Renaming<'a> {
    pub(super) level: &'a dyn Fn(Level) -> Option<Level>,
    pub(super) uid: &'a dyn Fn(usize) -> Option<usize>,
    /// What entering instance `uid` enters (its Δ_inst too), and which exclusive instances may
    /// then hold their loan at a scheduling point (`CapInfo::reach`, `CapInfo::loan_reach`);
    /// `None`: the instance alone.
    pub(super) reach: Option<ReachFn<'a>>,
    pub(super) region: &'a dyn Fn(&str) -> String,
    pub(super) fact: &'a dyn Fn(&Fact) -> Fact,
    /// Whether loans are renamed; else they are left empty, for the caller to instantiate.
    pub(super) loans: bool,
    /// What the edges to `OUTER` and the resume envelope's migration stand for: the handled
    /// body's effect at a `with` (`None` keeps them).
    pub(super) outer: Option<&'a Eff>,
}

/// Whether `c` is the resume envelope's migration (R-Clause's resume envelope).
pub(super) fn resume_moves(c: &Cause) -> bool {
    matches!(
        c,
        Cause::Iface(IfaceStep::ResumeNoMigrate | IfaceStep::ResumePinned)
    )
}

impl Eff {
    /// This effect under renaming `r`: an edge to `OUTER` becomes each of `r.outer`'s edges of
    /// that kind, at its level and with its causes, and the resume envelope's migration becomes
    /// `r.outer`'s.
    pub(super) fn rename(&self, r: &Renaming) -> Eff {
        // Every field, as `join` does, so a new one is renamed or said not to be. `backs` is
        // not: a backing runs where its owner's capability is entered (`CapInfo::backs`), which
        // `site_eff` adds for the renamed code.
        let Eff {
            aborts,
            raises,
            susp,
            strict,
            resumes,
            atoms,
            gets,
            caps,
            diverge,
            calls,
            given,
            enters,
            backs: _,
            susp_on,
            cleanup_on,
            cleanup_handed,
            cleanup_calls,
            takes,
            kept,
            sched,
            held: holds,
            loans,
            sites,
            why,
        } = self;
        let mut e = Eff::default();
        for to_a in [true, false] {
            let set = if to_a { aborts } else { susp };
            for &l in set {
                let why = if to_a {
                    self.aborts_why(|x| x == l)
                } else {
                    self.susp_why(|x| x == l)
                };
                let f = (r.fact)(&why);
                if f.is_empty() {
                    continue;
                }
                // Each target with whether its A edge may be other than a cancellation: an
                // edge to `OUTER` stands for the handled body's, of its kind.
                let targets: Vec<(Level, Fact, bool)> = match (l == OUTER, r.outer) {
                    (true, Some(o)) if to_a => (o.aborts.iter())
                        .map(|&t| (t, o.aborts_why(|x| x == t), o.raises.contains(&t)))
                        .collect(),
                    (true, Some(o)) => (o.susp.iter())
                        .map(|&t| (t, o.susp_why(|x| x == t), false))
                        .collect(),
                    _ => ((r.level)(l)
                        .map(|t| (t, f, raises.contains(&l)))
                        .into_iter())
                    .collect(),
                };
                for (t, f, raise) in targets {
                    if to_a {
                        e.abort(t, f, raise);
                    } else {
                        e.suspend(t, f);
                    }
                    if to_a {
                        if let Some(at) = sites.aborts.get(&l) {
                            e.sites.aborts.or_insert_with(t, || *at);
                        }
                    } else if let Some(at) = sites.susp.get(&l) {
                        e.sites.susp.or_insert_with(t, || *at);
                    }
                }
            }
        }
        if *strict {
            let why = held(&why.strict);
            let rest: Fact = why.iter().filter(|c| !resume_moves(c)).cloned().collect();
            let f = (r.fact)(&rest);
            if !f.is_empty() {
                e.migrate(f);
            }
            match r.outer {
                Some(o) if why.iter().any(resume_moves) => e.join(o.edges_to(|_| false)),
                None if why.iter().any(resume_moves) => {
                    e.migrate(why.iter().filter(|c| resume_moves(c)).cloned().collect())
                }
                _ => {}
            }
        }
        for &u in resumes {
            let f = (r.fact)(&self.resumes_why(u));
            if let Some(v) = (r.uid)(u).filter(|_| !f.is_empty()) {
                e.resume_on(v, f);
            }
        }
        for (a, l) in atoms {
            if let Some(t) = (r.level)(*l) {
                e.atoms.insert((a.clone(), t));
                if let Some(at) = sites.atoms.get(&(a.clone(), *l)) {
                    e.sites.atoms.or_insert_with((a.clone(), t), || *at);
                }
            }
        }
        e.gets = gets.iter().map(|g| (r.region)(g)).collect();
        e.caps = caps.iter().filter_map(|u| (r.uid)(*u)).collect();
        let insts = |us: &VecSet<usize>| -> VecSet<usize> {
            match r.reach {
                Some(reach) => us.iter().flat_map(|u| reach(*u).0).collect(),
                None => us.iter().filter_map(|u| (r.uid)(*u)).collect(),
            }
        };
        e.enters = insts(enters);
        e.susp_on = insts(susp_on);
        e.cleanup_on = insts(cleanup_on);
        e.cleanup_handed = (cleanup_handed.iter())
            .flat_map(|(g, i, u)| {
                let us = insts(&VecSet::from([*u]));
                us.into_iter().map(|u| (g.clone(), *i, u))
            })
            .collect();
        e.cleanup_calls = cleanup_calls.clone();
        if *diverge {
            let f = (r.fact)(&self.diverge_why());
            if !f.is_empty() {
                e.may_diverge(f);
                e.sites.diverge = sites.diverge;
            }
        }
        e.calls = calls.clone();
        e.given = (given.iter())
            .map(|(g, i, u)| (g.clone(), *i, u.and_then(|u| (r.uid)(u))))
            .collect();
        for t in takes {
            let Some(cap) = (r.uid)(t.cap) else { continue };
            let to = Take { cap, ..t.clone() };
            if let Some(at) = sites.takes.get(t) {
                e.sites.takes.or_insert_with(to.clone(), || *at);
            }
            e.takes.insert(to);
        }
        for (who, u, op) in kept {
            let Some(u) = (r.uid)(*u) else { continue };
            let mut add = |who| _ = e.kept.insert((who, u, op.clone()));
            match who {
                Taker::Cap(x, by) => {
                    if let Some(x) = (r.uid)(*x) {
                        add(Taker::Cap(x, by.clone()));
                    }
                }
                Taker::Callback(_) => add(who.clone()),
            }
        }
        if *sched {
            let f = (r.fact)(&self.sched_why());
            if !f.is_empty() {
                e.schedule(f);
            }
        }
        for &u in holds {
            let f = (r.fact)(&self.held_why(u));
            if f.is_empty() {
                continue;
            }
            match r.reach {
                // Entering a capability holds the loans of its `loan_reach` (`CapInfo::hold_loans`);
                // any other cause is the instance's own.
                Some(reach) => {
                    let quiet = |z| Cause::Cap(z, Narrowing::Attr(BoundAttr::Quiet));
                    let why = self.held_why(u);
                    if why.contains(&quiet(u)) {
                        for (z, f) in reach(u).1 {
                            e.hold(z, f);
                        }
                    }
                    let rest: Fact = why.into_iter().filter(|c| *c != quiet(u)).collect();
                    let f = (r.fact)(&rest);
                    if let Some(v) = (r.uid)(u).filter(|_| !f.is_empty()) {
                        e.hold(v, f);
                    }
                }
                None => {
                    if let Some(v) = (r.uid)(u) {
                        e.hold(v, f);
                    }
                }
            }
        }
        if !r.loans {
            return e;
        }
        e.loans = Loans {
            caps: (loans.caps.iter())
                .filter_map(|(a, b, h)| Some(((r.uid)(*a)?, (r.uid)(*b)?, *h)))
                .collect(),
            calls: (loans.calls.iter())
                .filter_map(|(a, g, h)| Some(((r.uid)(*a)?, g.clone(), *h)))
                .collect(),
        };
        e
    }
    /// The effect past the handler at `level`, which handles its edges and atoms.
    pub(super) fn without_level(&self, level: Level) -> Eff {
        let mut e = self.clone();
        e.aborts.remove(&level);
        e.raises.remove(&level);
        e.susp.remove(&level);
        e.atoms.retain(|(_, l)| *l != level);
        e
    }
    /// The effect of a task handed to the handler at `level`, as the code handing it over takes
    /// it: no edge, since the task takes edges only where it runs and only to that handler
    /// (R-Held clause 8, `Checker::task_edges`), and none of that handler's atoms.
    pub(super) fn handed_task(&self, level: Level) -> Eff {
        let mut e = self.without_level(level);
        e.aborts.clear();
        e.raises.clear();
        e.susp.clear();
        e.takes = VecSet::default();
        e
    }
    /// Whether joining it into an effect changes nothing there but dropping stale raises: no
    /// edge, flag, set, loan or site (its causes are read only through those).
    fn adds_nothing(&self) -> bool {
        let Eff {
            aborts,
            raises,
            susp,
            strict,
            resumes,
            atoms,
            gets,
            caps,
            diverge,
            calls,
            given,
            enters,
            backs,
            susp_on,
            cleanup_on,
            cleanup_handed,
            cleanup_calls,
            takes,
            kept,
            sched,
            held,
            loans:
                Loans {
                    caps: loan_caps,
                    calls: loan_calls,
                },
            sites:
                Sites {
                    atoms: site_atoms,
                    aborts: site_aborts,
                    susp: site_susp,
                    takes: site_takes,
                    diverge: site_diverge,
                },
            why: _,
        } = self;
        !(*strict || *diverge || *sched || site_diverge.is_some())
            && aborts.is_empty()
            && raises.is_empty()
            && susp.is_empty()
            && resumes.is_empty()
            && atoms.is_empty()
            && gets.is_empty()
            && caps.is_empty()
            && calls.is_empty()
            && given.is_empty()
            && enters.is_empty()
            && backs.is_empty()
            && susp_on.is_empty()
            && cleanup_on.is_empty()
            && cleanup_handed.is_empty()
            && cleanup_calls.is_empty()
            && takes.is_empty()
            && kept.is_empty()
            && held.is_empty()
            && loan_caps.is_empty()
            && loan_calls.is_empty()
            && site_atoms.is_empty()
            && site_aborts.is_empty()
            && site_susp.is_empty()
            && site_takes.is_empty()
    }
    pub(super) fn join(&mut self, o: Eff) {
        if o.adds_nothing() {
            #[cfg(debug_assertions)]
            let full = {
                let mut full = self.clone();
                full.join_all(o);
                full
            };
            let mine = &self.aborts;
            self.raises.retain(|l| mine.contains(l));
            #[cfg(debug_assertions)]
            debug_assert_eq!(*self, full, "a join of an effect that adds nothing");
            return;
        }
        self.join_all(o);
    }
    fn join_all(&mut self, o: Eff) {
        let Eff {
            aborts,
            raises,
            susp,
            strict,
            resumes,
            atoms,
            gets,
            caps,
            diverge,
            calls,
            given,
            enters,
            backs,
            susp_on,
            cleanup_on,
            cleanup_handed,
            cleanup_calls,
            takes,
            kept,
            sched,
            held,
            loans,
            sites,
            why,
        } = o;
        // Causes first: a fact this side holds unannotated stays `Fixed`.
        let w = &mut self.why;
        EffWhy::add_each(&mut w.aborts, &self.aborts, why.aborts, &aborts);
        EffWhy::add_each(&mut w.susp, &self.susp, why.susp, &susp);
        EffWhy::add(&mut w.strict, self.strict, why.strict, strict);
        EffWhy::add_each(&mut w.resumes, &self.resumes, why.resumes, &resumes);
        EffWhy::add(&mut w.sched, self.sched, why.sched, sched);
        EffWhy::add(&mut w.diverge, self.diverge, why.diverge, diverge);
        EffWhy::add_each(&mut w.held, &self.held, why.held, &held);
        // A raise this side lost with its edge (a cleared or retained `aborts`) is stale.
        let mine = &self.aborts;
        self.raises.retain(|l| mine.contains(l));
        self.raises
            .union(raises.into_iter().filter(|l| aborts.contains(l)).collect());
        self.aborts.union(aborts);
        self.susp.union(susp);
        self.strict |= strict;
        self.resumes.union(resumes);
        self.atoms.union(atoms);
        union(&mut self.gets, gets);
        self.caps.union(caps);
        self.diverge |= diverge;
        self.calls.union(calls);
        self.given.union(given);
        self.enters.union(enters);
        self.backs.union(backs);
        self.susp_on.union(susp_on);
        self.cleanup_on.union(cleanup_on);
        self.cleanup_handed.union(cleanup_handed);
        self.cleanup_calls.union(cleanup_calls);
        self.takes.union(takes);
        self.kept.union(kept);
        self.sched |= sched;
        self.held.union(held);
        self.loans.join(loans);
        self.sites.join(sites);
    }
    /// Forgets the A edges, where the code cannot abort or an abort of it is reported apart.
    pub(super) fn clear_aborts(&mut self) {
        self.aborts.clear();
        self.takes.retain(|t| t.susp);
    }
    /// The edge a perform of op `op` of `c` takes, `ed` of its kind, if any (`takes`).
    pub(super) fn take(&mut self, c: &CapInfo, op: &str, ed: Edges) {
        if ed.a || ed.s {
            self.takes.insert(Take {
                cap: c.uid,
                op: op.to_string(),
                susp: ed.s,
            });
        }
    }
    /// An A edge to `level`, caused by `why`; `raise`: it may be other than a cancellation
    /// (`raises`).
    pub(super) fn abort(&mut self, level: Level, why: Fact, raise: bool) {
        let new = self.aborts.insert(level);
        if raise {
            self.raises.insert(level);
        } else if new {
            self.raises.remove(&level);
        }
        Self::note(new, self.why.aborts.or_insert_with(level, Fact::new), why);
    }
    /// An S edge to `level`, caused by `why`: a suspension, and so a scheduling point by the
    /// same cause (R-Loan clause 7), which outlives the edge past the handler's `with`.
    pub(super) fn suspend(&mut self, level: Level, why: Fact) {
        self.schedule(why.clone());
        Self::note(
            self.susp.insert(level),
            self.why.susp.or_insert_with(level, Fact::new),
            why,
        );
    }
    /// A migration point (R-Migrate) caused by `why`.
    pub(super) fn migrate(&mut self, why: Fact) {
        Self::note(
            !std::mem::replace(&mut self.strict, true),
            &mut self.why.strict,
            why,
        );
    }
    /// An S edge under the `strict` migrating handler of instance `uid` (R-Migrate), by `why`.
    pub(super) fn resume_on(&mut self, uid: usize, why: Fact) {
        Self::note(
            self.resumes.insert(uid),
            self.why.resumes.or_insert_with(uid, Fact::new),
            why,
        );
    }
    /// Some point may migrate: the running thread, or a continuation that holds this frame.
    pub(super) fn migrates(&self) -> bool {
        self.strict || !self.resumes.is_empty()
    }
    /// Some point is a scheduling point, where other tasks may run (R-Loan clause 7): one this
    /// code reaches says so (`sched`, which every suspension and
    /// every code it runs that may suspend records), or it calls a callback, whose code is
    /// unknown and which a summary leaves to the closure each caller supplies.
    pub(super) fn schedules(&self) -> bool {
        self.sched || !self.calls.is_empty()
    }
    /// Drops the S-edge migration of instance `uid`, returning its causes when it held: past
    /// that handler's `with`, or for a task it runs, it moves nothing more.
    pub(super) fn settle(&mut self, uid: usize) -> Option<Fact> {
        let why = self.resumes_why(uid);
        self.why.resumes.remove(&uid);
        self.resumes.remove(&uid).then_some(why)
    }
    /// Drops the migration of the running thread and the scheduling point that only the instances
    /// `uids` cause: a closure's own capability parameters, whose clauses are the code's that
    /// supplies them, which takes both where it does (R-Call clause 3).
    pub(super) fn unmove_through(&mut self, uids: &[usize]) {
        let own =
            |c: &Cause| matches!(c, Cause::Cap(u, _) | Cause::Moves(u, _) if uids.contains(u));
        if self.strict && !self.why.strict.is_empty() && self.why.strict.iter().all(own) {
            self.strict = false;
            self.why.strict.clear();
        }
        if self.sched && self.why.sched.iter().any(own) {
            self.why.sched.retain(|c| !own(c));
            self.sched = !self.why.sched.is_empty();
        }
    }
    /// A scheduling point (R-Loan) caused by `why`.
    pub(super) fn schedule(&mut self, why: Fact) {
        Self::note(
            !std::mem::replace(&mut self.sched, true),
            &mut self.why.sched,
            why,
        );
    }
    pub(super) fn may_diverge(&mut self, why: Fact) {
        Self::note(
            !std::mem::replace(&mut self.diverge, true),
            &mut self.why.diverge,
            why,
        );
    }
    /// The one record of a capability in view this code runs as a carrier of a value it uses
    /// (R-BoundSupply clause 7), by identity, so every effect joined, folded or held from this
    /// one keeps it: an owner's or table's backing (`backs`).
    pub(super) fn record_run(&mut self, c: &CapInfo) {
        self.backs.insert(c.uid);
    }
    /// How this code runs capability `uid`, if at all: using it, charged its atom, or as a
    /// carrier of a value it uses, charging nothing for it (`record_run`).
    pub(super) fn runs(&self, uid: usize) -> Option<Run> {
        if self.caps.contains(&uid) {
            Some(Run::Charged)
        } else {
            self.backs.contains(&uid).then_some(Run::Uncharged)
        }
    }
    /// What code runs here with no capability (`reach`, R-NoAmbient): its `diverge` as this
    /// code's own divergence, its other ambient atoms at `level`.
    pub(super) fn charge_reach(&mut self, reach: &Reach, level: Level) {
        for a in reach.ambient.iter() {
            match Atom::row(a) {
                Atom::Ground(GroundAtom::Diverge) => self.may_diverge(fixed()),
                a => _ = self.atoms.insert((a, level)),
            }
        }
    }
    /// Forgets the possible `diverge` no capability's row causes: a trait bound's clause for a
    /// `terminates` op ends in `loop {}` only to take its op's type (R-Canon clause 4).
    pub(super) fn diverge_through_caps_only(&mut self) {
        self.why.diverge.remove(&Cause::Fixed);
        if self.why.diverge.is_empty() {
            self.diverge = false;
            self.sites.diverge = None;
        }
    }
    /// Exclusive instance `uid` may hold its receiver loan at a scheduling point, by `why`.
    pub(super) fn hold(&mut self, uid: usize, why: Fact) {
        Self::note(
            self.held.insert(uid),
            self.why.held.or_insert_with(uid, Fact::new),
            why,
        );
    }
    /// Only the A and S edges of this effect, to the levels `pick` selects, with causes.
    pub(super) fn ab_susp_to(&self, pick: impl Fn(Level) -> bool) -> Eff {
        let mut e = Eff::default();
        for &l in self.aborts.iter().filter(|l| pick(**l)) {
            e.abort(l, self.aborts_why(|x| x == l), self.raises.contains(&l));
        }
        for &l in self.susp.iter().filter(|l| pick(**l)) {
            e.suspend(l, self.susp_why(|x| x == l));
        }
        e
    }
    /// Only the edges and migration of this effect, to the levels `pick` selects, with causes.
    pub(super) fn edges_to(&self, pick: impl Fn(Level) -> bool) -> Eff {
        let mut e = self.ab_susp_to(pick);
        if self.strict {
            e.migrate(held(&self.why.strict));
        }
        for &u in &self.resumes {
            e.resume_on(u, self.resumes_why(u));
        }
        e
    }
    /// Adds `why` to a fact's causes, first cleared of stale entries if it did not hold (`new`).
    fn note(new: bool, f: &mut Fact, why: Fact) {
        if new {
            f.clear();
        }
        f.extend(why);
    }
    /// Why the A edges to the levels `pick` selects hold.
    pub(super) fn aborts_why(&self, pick: impl Fn(Level) -> bool) -> Fact {
        Self::keys_why(&self.aborts, &self.why.aborts, pick)
    }
    /// Why the S edges to the levels `pick` selects hold.
    pub(super) fn susp_why(&self, pick: impl Fn(Level) -> bool) -> Fact {
        Self::keys_why(&self.susp, &self.why.susp, pick)
    }
    fn keys_why<K: Ord + Copy>(
        set: &VecSet<K>,
        why: &VecMap<K, Fact>,
        pick: impl Fn(K) -> bool,
    ) -> Fact {
        (set.iter().filter(|k| pick(**k)))
            .flat_map(|k| why.get(k).map_or_else(fixed, held))
            .collect()
    }
    /// Why some point may migrate (`migrates`): the running thread or a continuation.
    pub(super) fn strict_why(&self) -> Fact {
        let mut f = Self::flag_why(self.strict, &self.why.strict);
        f.extend(Self::keys_why(&self.resumes, &self.why.resumes, |_| true));
        f
    }
    /// Why the S-edge migration of instance `uid` holds.
    pub(super) fn resumes_why(&self, uid: usize) -> Fact {
        Self::keys_why(&self.resumes, &self.why.resumes, |u| u == uid)
    }
    pub(super) fn sched_why(&self) -> Fact {
        Self::flag_why(self.sched, &self.why.sched)
    }
    pub(super) fn diverge_why(&self) -> Fact {
        Self::flag_why(self.diverge, &self.why.diverge)
    }
    /// Why exclusive instance `uid` may hold its loan at a scheduling point.
    pub(super) fn held_why(&self, uid: usize) -> Fact {
        Self::keys_why(&self.held, &self.why.held, |u| u == uid)
    }
    fn flag_why(holds: bool, why: &Fact) -> Fact {
        if holds { held(why) } else { Fact::new() }
    }
    /// Why the edges `e` hold, at any level.
    pub(super) fn edges_why(&self, e: Edges) -> Fact {
        let mut f = self.aborts_why(|_| e.a);
        f.extend(self.susp_why(|_| e.s));
        f
    }
    /// `join` for the effect of code checked elsewhere (a handler's clauses or `finally`): its
    /// atoms and edges arise at this expression, not at their sites in that code.
    pub(super) fn join_here(&mut self, mut o: Eff) {
        o.sites = Sites::default();
        self.join(o);
    }
    /// `join` for the effect of a closure whose edges are judged where it is handed over: each
    /// keeps its place in it.
    pub(super) fn join_inside(&mut self, mut o: Eff) {
        o.sites.diverge = None;
        self.join(o);
    }
    /// Attributes every atom and edge without a site yet to expression `id` at `span`.
    pub(super) fn mark_sites(&mut self, span: Span, id: ExprId) {
        let s = &mut self.sites;
        for a in &self.atoms {
            if !s.atoms.contains_key(a) {
                s.atoms.or_insert_with(a.clone(), || span);
            }
        }
        for &l in &self.aborts {
            s.aborts.or_insert_with(l, || (span, id));
        }
        for &l in &self.susp {
            s.susp.or_insert_with(l, || span);
        }
        for t in &self.takes {
            if !s.takes.contains_key(t) {
                s.takes.or_insert_with(t.clone(), || span);
            }
        }
        if self.diverge {
            s.diverge.get_or_insert(span);
        }
    }
    /// Where atom `a` of `names()` first arose.
    pub(super) fn site_of(&self, a: &Atom) -> Option<Span> {
        if *a == Atom::Ground(GroundAtom::Diverge) && self.diverge {
            return self.sites.diverge;
        }
        (self.atoms.iter())
            .filter(|(x, _)| x == a)
            .filter_map(|k| self.sites.atoms.get(k).copied())
            .min()
    }
    /// Where the first of edges `e` that this effect has arose.
    pub(super) fn edge_site(&self, e: Edges) -> Option<Span> {
        let a = (self.aborts.iter()).filter_map(|l| self.sites.aborts.get(l).map(|s| s.0));
        let s = (self.susp.iter()).filter_map(|l| self.sites.susp.get(l).copied());
        (a.filter(|_| e.a)).chain(s.filter(|_| e.s)).min()
    }
    /// Where the first edge to the handler at `level` arose.
    pub(super) fn level_site(&self, level: Level) -> Option<Span> {
        let a = (self.sites.aborts.get(&level)).filter(|_| self.aborts.contains(&level));
        let s = (self.sites.susp.get(&level)).filter(|_| self.susp.contains(&level));
        a.map(|a| a.0).into_iter().chain(s.copied()).min()
    }
    /// Where the A edge to the handler at `level` arose.
    pub(super) fn abort_site_at(&self, level: Level) -> Option<Span> {
        (self.sites.aborts.get(&level))
            .filter(|_| self.aborts.contains(&level))
            .map(|a| a.0)
    }
    /// The expression the first A edge of this effect arose at, and its span.
    pub(super) fn abort_site(&self) -> Option<(Span, ExprId)> {
        (self.aborts.iter())
            .filter_map(|l| self.sites.aborts.get(l).copied())
            .min()
    }
    /// The ops of instance `uid` this code may pause through (`takes`): its own performs', and
    /// those a call, a `destroy` or a handler installed over it takes S edges by.
    pub(super) fn pauses(&self, uid: usize) -> BTreeSet<String> {
        (self.takes.iter())
            .filter(|t| t.susp && t.cap == uid)
            .map(|t| t.op.clone())
            .collect()
    }
    /// The op the first of the `takes` that `pick` selects is through, and where.
    fn first_take(&self, pick: impl Fn(&Take) -> bool) -> Option<(&str, Span)> {
        (self.takes.iter())
            .filter(|t| pick(t))
            .filter_map(|t| Some((t.op.as_str(), *self.sites.takes.get(t)?)))
            .min_by_key(|&(op, at)| (at, op))
    }
    /// What this code does that a limit admitting only edges `admitted` excludes (R-Residual
    /// clause 5): the first op it may pause through, then the first other one it may abort
    /// through. An op's cancellation is of its pause, so where that is excluded it is no second
    /// fault.
    pub(super) fn beyond(&self, admitted: Edges) -> Vec<Beyond<'_>> {
        let mut out = Vec::new();
        let paused = !admitted.s && !self.susp.is_empty();
        if paused {
            let first = self.first_take(|t| t.susp);
            out.push(Beyond {
                op: first.map(|(op, _)| op),
                verb: "pause",
                at: first.map(|(_, at)| at).or(self.edge_site(ONLY_S)),
                why: self.susp_why(|_| true),
            });
        }
        if !admitted.a {
            let of = |c: &Cause, t: &Take| matches!(c, Cause::Cap(u, Narrowing::Kind(op, _)) if t.cap == *u && t.op == *op);
            let mut why = self.aborts_why(|_| true);
            if paused {
                why.retain(|c| !self.takes.iter().any(|t| t.susp && of(c, t)));
            }
            if !why.is_empty() {
                let first = self.first_take(|t| why.iter().any(|c| of(c, t)));
                out.push(Beyond {
                    op: first.map(|(op, _)| op),
                    verb: "abort",
                    at: first.map(|(_, at)| at).or(self.edge_site(ONLY_A)),
                    why,
                });
            }
        }
        out
    }
    /// The edges `extra` where taking them is one fault, whatever takes them: told by the first of
    /// `beyond`, and removed only with every cause of each.
    pub(super) fn breach(&self, extra: Edges) -> Option<Beyond<'_>> {
        let first = self.beyond(Edges::ALL.minus(extra)).into_iter().next()?;
        Some(Beyond {
            why: self.edges_why(extra),
            ..first
        })
    }
    pub(super) fn diverge_site(&self) -> Option<Span> {
        self.sites.diverge.filter(|_| self.diverge)
    }
    pub(super) fn edges(&self) -> Edges {
        Edges {
            a: !self.aborts.is_empty(),
            s: !self.susp.is_empty(),
        }
    }
    pub(super) fn names(&self) -> BTreeSet<Atom> {
        let mut s: BTreeSet<Atom> = self.atoms.iter().map(|(a, _)| a.clone()).collect();
        if self.diverge {
            s.insert(Atom::Ground(GroundAtom::Diverge));
        }
        s
    }
}

/// An edge some code takes that a limit on it excludes (`Eff::beyond`).
pub(super) struct Beyond<'e> {
    /// The op it is through; `None` for an `abort(v)` or an exit out of a `with`.
    pub(super) op: Option<&'e str>,
    pub(super) verb: &'static str,
    /// Where it arose.
    pub(super) at: Option<Span>,
    pub(super) why: Fact,
}

/// `` `sleep` may pause ``.
impl fmt::Display for Beyond<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.op {
            Some(op) => write!(f, "`{op}` may {}", self.verb),
            None => write!(f, "this code may {}", self.verb),
        }
    }
}

impl Beyond<'_> {
    /// The sentence that `who` breaks a promise by it.
    pub(super) fn against(&self, who: &str) -> String {
        format!("{self}, but {who} promises not to")
    }
}

/// How `Checker::ways` tells of an op: a note's text, or the place in a closure that takes it.
pub(super) enum Told {
    Note(String),
    Inside(Span),
}

/// How code comes to take an edge through an op it does not name (`Checker::ways`).
pub(super) enum Taking<'a> {
    /// A value of this type ends there.
    Drop(&'a Ty),
    /// The `finally` of this handler runs as its `with`, there, ends.
    Finally(&'a str),
    /// A clause of this handler, installed there, takes it.
    Clause(&'a str),
    /// This function, called there, hands the capability shown so to a callback.
    Hands(&'a str, String),
}

impl Checker<'_> {
    /// Records that the edges of `takes` arise at `at` by `way`; the first told of an op stands.
    pub(super) fn record_way<'t>(
        &mut self,
        takes: impl Iterator<Item = &'t Take>,
        at: Span,
        way: &Taking<'_>,
    ) {
        for t in takes {
            let known = self.ways.entry(at).or_default();
            if known.iter().any(|(op, _)| *op == t.op) {
                continue;
            }
            let (op, does) = (&t.op, if t.susp { "pause" } else { "abort" });
            let msg = match way {
                Taking::Drop(ty) => format!(
                    "a value of type `{ty}` ends here, and its drop may {does} through `{op}`"
                ),
                Taking::Finally(h) => {
                    format!("the `finally` of `{h}`, installed here, may {does} through `{op}`")
                }
                Taking::Clause(h) => {
                    format!("a clause of `{h}`, installed here, may {does} through `{op}`")
                }
                Taking::Hands(f, c) => format!(
                    "`{f}`, called here, may {does} through `{op}`: it hands `{c}` to a callback, which may do all that `{c}` can"
                ),
            };
            known.push((op.clone(), Told::Note(msg)));
        }
    }

    /// Records that code of effect `eff`, handed over at `at`, pauses there where it does itself.
    pub(super) fn record_inside(&mut self, eff: &Eff, at: Span) {
        for t in eff.takes.iter().filter(|t| t.susp) {
            let Some(&inner) = eff.sites.takes.get(t) else {
                continue;
            };
            if inner == at {
                continue;
            }
            let known = self.ways.entry(at).or_default();
            if !known.iter().any(|(op, _)| *op == t.op) {
                known.push((t.op.clone(), Told::Inside(inner)));
            }
        }
    }

    /// How the code being checked comes to `x`, where that is not by its op's name: a note there;
    /// and where `x` arises elsewhere than at `told`, one that says where all the same.
    pub(super) fn way(&self, x: &Beyond<'_>, told: Option<Span>) -> Option<Note> {
        let mut at = x.at?;
        if let Some(op) = x.op {
            let mut seen = Vec::new();
            while let Some(known) = self.ways.get(&at) {
                match known.iter().find(|(o, _)| o == op) {
                    // Generated code may have one place for a call and the closure it is given.
                    Some((_, Told::Inside(inner))) if !seen.contains(inner) => {
                        seen.push(at);
                        at = *inner;
                    }
                    Some((_, Told::Note(msg))) => {
                        return Some(Note {
                            span: at,
                            msg: msg.clone(),
                            surface: None,
                        });
                    }
                    _ => break,
                }
            }
        }
        let note = |msg| Note {
            span: at,
            msg,
            surface: None,
        };
        if let Some(op) = x.op {
            // An item is `name__its__module` in Core W.
            if let Some(callee) = self.called_at(at)
                && callee.split("__").next() != Some(op)
            {
                let verb = x.verb;
                return Some(note(format!(
                    "`{callee}`, called here, may {verb} through `{op}`"
                )));
            }
        }
        (told != Some(at)).then(|| note(format!("{x} here")))
    }

    /// The function or closure that the unit being checked calls by name at `at`.
    fn called_at(&self, at: Span) -> Option<&str> {
        let blocks: Vec<&Block> = match self.checking? {
            Unit::Fn(n) | Unit::Extern(n) => vec![self.idx.callee(n)?.body],
            Unit::Drop(n) => vec![&self.idx.struct_decl(n)?.drop.as_ref()?.body],
            Unit::Handler(n) => {
                let h = self.idx.handler(n)?;
                (h.clauses.iter().map(|c| &c.body))
                    .chain(&h.finally)
                    .collect()
            }
            Unit::Const(_) => return None,
        };
        blocks.into_iter().find_map(|b| {
            let call = find_expr(b, |e| {
                e.span == at && matches!(e.kind, ExprKind::Call { .. })
            })?;
            match &call.kind {
                ExprKind::Call { callee, .. } => Some(callee.as_str()),
                _ => None,
            }
        })
    }
}

#[derive(Clone, Debug)]
pub(super) struct CapInfo {
    /// Shared: copies of a capability (bindings, closure captures, supplied lists) share it.
    pub(super) sig: Rc<CapSig>,
    pub(super) level: Level,
    /// What each use of a capability of level `OPAQUE` charges outside every handler: its
    /// clause row, but for an owner's `alloc` only the `Alloc` of a backing out of view (R-Owner
    /// clause 7). Its clause row (`sig.row`) also holds the atoms and rows of its backings in
    /// view, which run inside its clauses (R-BoundSupply clause 3) and were charged where the
    /// owner was made.
    pub(super) use_row: Rc<BTreeSet<Atom>>,
    pub(super) uid: usize,
    /// What a use of the capability depends on (R-Escape): the handler instance, a region
    /// capability's owner, or a capability parameter; `None` where nothing can end it first.
    pub(super) node: Option<usize>,
    /// The node of the handler's state, which an op result that borrows it depends on.
    pub(super) state: Option<usize>,
    /// Per op whose result can hold a borrow: what it borrows. `None` when the clauses are not
    /// known here: such a result may borrow anything (`state`, else `node`).
    pub(super) results: Option<std::sync::Arc<BTreeMap<String, OpResult>>>,
    /// A user allocator's region is introduced by this binding; `node` is its evidence.
    pub(super) owns_region: bool,
    /// The capabilities, by uid, whose clauses this one's may run: its Δ_inst, transitively;
    /// empty for a capability parameter (R-NoReentry). Each with its `excl` fact: a loan of
    /// this capability's state may be a loan of theirs (R-Loan clause 3), in their mode.
    pub(super) reach: Rc<BTreeMap<usize, Fact>>,
    /// The instances, by uid, of which entering this capability may hold a loan at a
    /// scheduling point, each with why (R-Loan clause 12): an exclusive one whose clause holds
    /// its receiver loan there (itself and its Δ_inst's), or one whose state its clauses hold a
    /// borrow of there, and those of its Δ_inst's.
    pub(super) loan_reach: Rc<BTreeMap<usize, Fact>>,
    /// The region storage its clauses may write when it is entered (perform, a call or `with`
    /// handed it), in the regions of the code that installed it: through handles in its state,
    /// its Δ_inst's, and those of the backings of the owners its state holds. What a clause
    /// writes through its parameters each perform charges from the op's declared parameter
    /// types, whatever the handler (R-Spawn clause 22). Empty for a capability parameter: the
    /// code supplying it charges its state's writes at that call.
    pub(super) puts: Rc<BTreeSet<Storage>>,
    /// Those of `puts` its handler's own code alone writes: its `with` judged them against the
    /// types of its ops' parameters (R-Spawn clause 25).
    pub(super) own_puts: Rc<BTreeSet<Storage>>,
    /// The types of the values its fields hold, in the regions of the code that installed it:
    /// its clauses may read what their handles name, which no node its state reaches says, and
    /// write there. Empty for a capability parameter.
    pub(super) fields: Rc<Vec<Ty>>,
    /// Why a handler instance's properties that come from its Δ_inst hold (R-Bound); `None`
    /// when they are its own.
    pub(super) why: Option<Rc<SigWhy>>,
    /// The instances, by uid, that entering it runs as an owner's backing, the `Alloc`
    /// instances with their Δ_inst (R-Owner clause 5): a region capability's owner's, a
    /// handler instance's Δ_inst's, and the backings of the owners its state holds that its
    /// clauses use. Entering it enters them (R-Loan); the last are not its Δ_inst (`reach`),
    /// so its token's portability does not stand for theirs (decision 708).
    pub(super) backs: Rc<BTreeSet<usize>>,
    /// Per op whose clause runs on its perform site (`tail`, `fallible`, `terminal`), the A
    /// edges that clause takes through the capabilities its instance was given, at their levels
    /// here, with their causes (R-With's ω_esc): wherever the op runs, those aborts start there
    /// (R-Conform clause 3). Empty for a capability parameter, whose clauses its caller knows.
    pub(super) escapes: Rc<Escapes>,
    /// For a capability parameter whose bound has it `inside` (R-Bound), the nodes it names
    /// here: another capability parameter's instance and state, a borrow parameter's referents,
    /// a callback literal's captures. Its `with` began after each was bound, so a `held` task
    /// may depend on them (R-Held clause 10). Empty for any other capability.
    pub(super) inside: Rc<BTreeSet<usize>>,
    /// A trait capability a canonical handler takes at a type parameter, in its own clauses:
    /// always a canonical installation (R-Canon clauses 1, 5, 10), whose handler has no fields.
    pub(super) canon_nested: bool,
    /// The handler a `with` in view installs it from, as Core W names it; `None` for a
    /// capability parameter. A perform reads what its clause stores (`InstSummary::within`).
    pub(super) handler: Option<Rc<str>>,
    /// A `with` in view installs it from a handler whose clauses forward their `held`
    /// arguments (R-Held clause 1): the uids of the Δ_inst capabilities they forward to, the
    /// executors whose delimiters run the tasks. A task held by it is judged by what it reads
    /// as this instance's, by its S and A edges as each executor's (R-Held clause 8).
    pub(super) forwards: Rc<[usize]>,
}

/// Per op, the A edges its inline clause escapes with (`CapInfo::escapes`), each with whether
/// it may be other than a cancellation (`Eff::raises`).
pub(super) type Escapes = BTreeMap<String, Vec<(Level, Fact, bool)>>;

/// Why a handler instance's token is not portable, may migrate, schedule or diverge: its
/// Δ_inst's causes, with `Fixed` for what it does itself.
#[derive(Clone, Debug, Default)]
pub(super) struct SigWhy {
    /// Why the token is not portable (R-ShareCap clause 1).
    pub(super) portable: Fact,
    /// Why the instance does not meet a `shared` bound: an exclusive receiver, a non-portable
    /// state, a Δ_inst token not `shared` and portable.
    pub(super) unshared: Fact,
    /// Its clauses write its state plainly, or keep a value across `resume` that may not
    /// change threads: its token is affine anyway (R-SharedState, R-ShareCap).
    pub(super) writes: bool,
    pub(super) migrates: Fact,
    pub(super) sched: Fact,
    pub(super) diverge: Fact,
}

impl CapInfo {
    pub(super) fn new(sig: CapSig, level: Level, uid: usize) -> Self {
        let loan_reach = Rc::new(
            (sig.loan_sched.then(|| (uid, loan_quiet(uid))))
                .into_iter()
                .collect(),
        );
        CapInfo {
            use_row: Rc::new(sig.row.clone()),
            sig: Rc::new(sig),
            level,
            uid,
            node: None,
            state: None,
            results: None,
            owns_region: false,
            reach: Rc::default(),
            loan_reach,
            puts: Rc::default(),
            own_puts: Rc::default(),
            fields: Rc::default(),
            backs: Rc::default(),
            escapes: Rc::default(),
            inside: Rc::default(),
            why: None,
            canon_nested: false,
            handler: None,
            forwards: Rc::from([]),
        }
    }

    /// The dependency nodes this capability names in its context: `node`, `state` and
    /// `inside`, which another context sees re-indexed (`remap`).
    pub(super) fn nodes(&self) -> Vec<usize> {
        let mut out: Vec<usize> = self.node.into_iter().chain(self.state).collect();
        out.extend(self.inside.iter().copied());
        out
    }

    /// This capability as a context that sees each node `o` it names as `f(o)` (a closure
    /// body's copies of the enclosing code's: `nodes`), or `None` where one is not seen there.
    /// The one translation of a capability across a closure boundary (decision 6863): it names
    /// every field, so a field added here must say whether it names a node.
    pub(super) fn remap(&self, f: &dyn Fn(usize) -> Option<usize>) -> Option<CapInfo> {
        let CapInfo {
            sig,
            level,
            use_row,
            uid,
            node,
            state,
            results,
            owns_region,
            reach,
            loan_reach,
            puts,
            own_puts,
            fields,
            why,
            backs,
            escapes,
            inside,
            canon_nested,
            handler,
            forwards,
        } = self;
        let opt = |o: &Option<usize>| o.map_or(Some(None), |x| f(x).map(Some));
        Some(CapInfo {
            sig: sig.clone(),
            level: *level,
            use_row: use_row.clone(),
            uid: *uid,
            node: opt(node)?,
            state: opt(state)?,
            results: results.clone(),
            owns_region: *owns_region,
            // Uids, regions and causes, which every context shares.
            reach: reach.clone(),
            loan_reach: loan_reach.clone(),
            puts: puts.clone(),
            own_puts: own_puts.clone(),
            fields: fields.clone(),
            why: why.clone(),
            backs: backs.clone(),
            escapes: escapes.clone(),
            inside: match inside.is_empty() {
                true => inside.clone(),
                false => Rc::new(inside.iter().map(|&o| f(o)).collect::<Option<_>>()?),
            },
            canon_nested: *canon_nested,
            handler: handler.clone(),
            forwards: forwards.clone(),
        })
    }
    /// The fact that this capability is wider than `n`: its own component, or what a handler
    /// instance's comes from.
    pub(super) fn cause(&self, n: Narrowing) -> Fact {
        let derived = |w: &SigWhy| match &n {
            Narrowing::Attr(BoundAttr::Portable) if w.writes => Some(fixed()),
            Narrowing::Attr(BoundAttr::Portable) => Some(held(&w.portable)),
            Narrowing::Attr(BoundAttr::Shared) => Some(held(&w.unshared)),
            Narrowing::Attr(BoundAttr::Any | BoundAttr::Unpinned) => Some(held(&w.migrates)),
            Narrowing::Attr(BoundAttr::Quiet) => Some(held(&w.sched)),
            Narrowing::Attr(BoundAttr::Terminates) => Some(held(&w.diverge)),
            Narrowing::Attr(BoundAttr::Local | BoundAttr::Movable | BoundAttr::Forget)
            | Narrowing::Kind(..)
            | Narrowing::Row(_) => None,
            // A handler instance's `with` is where it is: nothing it was given moves it.
            Narrowing::Inside(_) => Some(fixed()),
        };
        (self.why.as_deref().and_then(derived))
            .unwrap_or_else(|| Fact::from([Cause::Cap(self.uid, n)]))
    }
    /// The fact that this instance's own receiver is exclusive, so that even a shared borrow of
    /// its state conflicts with entering it (R-Loan, Mode); empty under `shared`. A `shared`
    /// bound admits only instances whose Δ_inst is `shared` too (`inst_shared`).
    pub(super) fn excl(&self) -> Fact {
        match self.sig.attrs.recv {
            Recv::Excl => self.cause(Narrowing::Attr(BoundAttr::Shared)),
            Recv::Shared => Fact::new(),
        }
    }
    /// The loan a clause of this instance holds of its own receiver while it runs.
    pub(super) fn receiver(&self) -> BTreeMap<usize, Fact> {
        BTreeMap::from([(self.uid, self.excl())])
    }
    /// What entering this capability enters (R-NoReentry, R-Loan): its instance, then the
    /// Δ_inst instances its clauses may run (`reach`). The one answer every entry reads: a
    /// perform or call (`enter_cap`), a `with` instantiating an entry of its Δ_inst
    /// (`site_eff`), an instance installed with this capability in its Δ_inst (`reached`).
    pub(super) fn entered(&self) -> impl Iterator<Item = usize> + Clone + '_ {
        std::iter::once(self.uid).chain(self.reach.keys().copied())
    }
    /// `entered`, each with its `excl` fact: what an instance given this capability reaches.
    pub(super) fn reached(&self) -> impl Iterator<Item = (usize, Fact)> + '_ {
        let deeper = self.reach.iter().map(|(u, f)| (*u, f.clone()));
        std::iter::once((self.uid, self.excl())).chain(deeper)
    }
    /// The fact that this capability has migration `via`: its own, or its Δ_inst's.
    pub(super) fn moves(&self, via: Via) -> Fact {
        match self.why.as_deref() {
            Some(w) => held(&w.migrates),
            None => Fact::from([Cause::Moves(self.uid, via)]),
        }
    }
    /// The fact that `op`'s clause may take one of edges `e`: narrowing its kind removes them,
    /// unless no kind does. Bound inference narrows A edges only: an S edge is fixed (R-Bound
    /// clause 7), so the callers pass `ONLY_A`.
    pub(super) fn kind_cause(&self, op: &str, e: Edges) -> Fact {
        match self.sig.kinds.get(op).and_then(|&k| kind_without(k, e)) {
            Some(k) => self.cause(Narrowing::Kind(op.to_string(), k)),
            None => fixed(),
        }
    }
    /// The fact that some op of `ops` (`None`: any) takes one of edges `e` (`shielded`: under a
    /// covering `shield`). Empty when none does.
    pub(super) fn kinds_cause(
        &self,
        ops: Option<&BTreeSet<&str>>,
        e: Edges,
        shielded: bool,
    ) -> Fact {
        (self.sig.kinds.iter())
            .filter(|(op, _)| ops.is_none_or(|s| s.contains(op.as_str())))
            .filter(|(_, k)| op_edges(**k, shielded).intersect(e) != Edges::default())
            .flat_map(|(op, _)| self.kind_cause(op, e))
            .collect()
    }
    /// Whether some op of `ops` (`None`: any) aborts other than by cancelling: a `raise` or
    /// `fallible` one (`Eff::raises`).
    pub(super) fn raises_through(&self, ops: Option<&BTreeSet<&str>>) -> bool {
        (self.sig.kinds.iter())
            .filter(|(op, _)| ops.is_none_or(|s| s.contains(op.as_str())))
            .any(|(_, k)| matches!(k, Kind::Raise | Kind::Fallible))
    }
    /// Holds its loans on `e`: entering it schedules under them (R-Loan).
    pub(super) fn hold_loans(&self, e: &mut Eff) {
        for (&z, f) in self.loan_reach.iter() {
            e.hold(z, f.clone());
        }
    }
    /// Takes on `e` the escapes of the inline clauses of ops `ops` (`None`: any), which run
    /// where an A edge enters this capability (`escapes`).
    pub(super) fn escape_into(&self, ops: Option<&BTreeSet<&str>>, e: &mut Eff) {
        let picked =
            (self.escapes.iter()).filter(|(op, _)| ops.is_none_or(|s| s.contains(op.as_str())));
        for (l, why, raise) in picked.flat_map(|(_, v)| v) {
            e.abort(*l, why.clone(), *raise);
        }
    }
}

/// What a clause's result may borrow, seen from its perform site or `with`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct OpResult {
    /// The handler's state (`&self.f`).
    pub(super) state: bool,
    /// What the handler's fields borrow (`self.r`), or an outer capability's op result.
    pub(super) deps: bool,
    /// The perform site's frame (a borrow parameter).
    pub(super) frame: bool,
    /// The state of a capability in Δ_inst (an op result of it).
    pub(super) inst: bool,
    /// Another argument: what the clause stores through a parameter may borrow what the
    /// perform passes for another one. Without it a perform crosses no arguments (R-HandOut).
    pub(super) args: bool,
}

impl OpResult {
    pub(super) fn join(&mut self, o: OpResult) {
        self.state |= o.state;
        self.deps |= o.deps;
        self.frame |= o.frame;
        self.inst |= o.inst;
        self.args |= o.args;
    }
    /// Every component of `self` is one of `o`'s.
    pub(super) fn within(self, o: OpResult) -> bool {
        (!self.state || o.state)
            && (!self.deps || o.deps)
            && (!self.frame || o.frame)
            && (!self.inst || o.inst)
            && (!self.args || o.args)
    }
}

/// The edges an op's callback argument may take where its clause calls it (R-Envelope): none
/// where a `terminal` clause may run it, as one may implement a `raise` op (R-Conform), no S
/// under an exclusive receiver's loan (R-Loan).
pub(super) fn op_arg_env(attrs: &HandlerAttrs, role: Role, kind: Kind) -> Edges {
    if may_halt(kind) {
        return Edges::default();
    }
    Edges {
        s: attrs.recv == Recv::Shared || role.allocator(),
        ..Edges::ALL
    }
}

/// What to write so that a callback declared `at` takes no edge but `takes`, and what its
/// suppliers then write (R-Envelope).
pub(super) fn to_admit(takes: Edges, at: &str) -> String {
    let then = match takes.a {
        true => "",
        false => {
            "; who hands one that may abort through a capability then narrows that, as `Alloc {alloc: tail}`"
        }
    };
    format!("write `within edges {takes}` in its type {at}{then}")
}

/// A clause of an op of kind `kind` may be `terminal`, which runs the op's callback arguments
/// under its halting frame (R-Conform's termination restriction).
pub(super) fn may_halt(kind: Kind) -> bool {
    kind_conforms(kind, Kind::Terminal)
}

/// What entering capability `c` with edges `ed` adds to `e`, each edge and flag with the
/// component of the capability that causes it (R-Bound); `op` is the op performed, if any;
/// `raise`: its A edge may be other than a cancellation (`Eff::raises`).
pub(super) fn enter_cap(
    e: &mut Eff,
    c: &CapInfo,
    (ed, raise): (Edges, bool),
    a_why: impl FnOnce() -> Fact,
    op: Option<&str>,
) {
    e.caps.insert(c.uid);
    e.enters.extend(c.entered());
    e.backs.extend(c.backs.iter().copied());
    if let Some(op) = op {
        e.take(c, op, ed);
    }
    if ed.a {
        e.abort(c.level, a_why(), raise);
        // The op's clause, run inline, aborts through what its instance was given from here.
        if let Some(op) = op {
            c.escape_into(Some(&BTreeSet::from([op])), e);
        }
    }
    if ed.s {
        e.suspend(c.level, fixed());
        if c.sig.migrates {
            e.resume_on(c.uid, c.moves(Via::Resume));
        }
    }
    if c.sig.may_diverge() {
        e.may_diverge(c.cause(Narrowing::Attr(BoundAttr::Terminates)));
    }
    // A suspension is a scheduling point (`Eff::suspend`), and so is a non-suspending entry of
    // clauses that may reach one (R-Loan clause 7).
    if !ed.s && c.sig.sched {
        e.schedule(c.cause(Narrowing::Attr(BoundAttr::Quiet)));
    }
    // Its suspending clauses, or one of Δ_inst's, may run here (R-FrameAlloc clause 8): a
    // non-suspending entry runs a clause that cannot suspend (R-Conform).
    if ed.s {
        e.susp_on.extend(c.entered());
    }
    c.hold_loans(e);
}

impl CapInfo {
    /// The instances a loan of capability `c`'s state may borrow, each with its `excl` fact:
    /// its own, or, through an op result of its clauses, one of its Δ_inst (R-Loan clause 3).
    /// A loan is of that instance's state and conflicts in its mode, never `c`'s.
    pub(super) fn lent(&self) -> BTreeMap<usize, Fact> {
        let mut lent = (*self.reach).clone();
        lent.insert(self.uid, self.excl());
        lent
    }

    /// What a callee's or a clause's record of a borrow of the state of `c` (R-Loan clause 12:
    /// a pair, a `Sched` or a `Callback` record) may be a loan of, each with its `excl` fact.
    /// The code took it through an op result or store of `c`'s ops, which it could not see
    /// (R-Loan clause 3): such a record holds no receiver, a perform's of the clauses it hands
    /// an owner on to being a backing's. So where `c`'s clauses are known here (`results`, read
    /// from their
    /// declarations, R-HandOut clause 4), it is of `c`'s own state only if one of its ops may
    /// hand that out, and of its Δ_inst's only if one may hand out one of theirs. Where they
    /// are not, `lent`.
    pub(super) fn handed_lent(&self) -> BTreeMap<usize, Fact> {
        let Some(results) = &self.results else {
            return CapInfo::lent(self);
        };
        let mut lent = match results.values().any(|r| r.inst) {
            true => (*self.reach).clone(),
            false => BTreeMap::new(),
        };
        if results.values().any(|r| r.state) {
            lent.insert(self.uid, self.excl());
        }
        lent
    }

    /// What a borrow of `c`'s state node here may be a loan of. Where `c`'s clauses are not
    /// known here (a capability parameter, a Δ_inst capability of handler-local code): `c` and
    /// every instance in its Δ_inst. Where they are, `c` alone: an op result of `c` that borrows
    /// a Δ_inst instance's state also reaches the state node of each Δ_inst instance in scope
    /// (`op_deps`), and the last of those down any chain is one whose clauses are not known
    /// here, whose node stands for the rest (R-Loan clause 3).
    pub(super) fn node_lent(&self) -> BTreeMap<usize, Fact> {
        if self.results.is_some() {
            BTreeMap::from([(self.uid, self.excl())])
        } else {
            CapInfo::lent(self)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An effect past the handler of its only edge keeps where that edge arose (`without_level`
    /// drops the edge, not its site): it is no effect that adds nothing, and a join takes the
    /// site, as the full join does.
    #[test]
    fn a_join_takes_the_sites_an_effect_keeps_past_its_edges() {
        let mut inner = Eff::default();
        inner.abort(Level(0), Fact::new(), false);
        inner.mark_sites(Span::default(), ExprId::default());
        let past = inner.without_level(Level(0));
        assert!(past.aborts.is_empty() && !past.adds_nothing());
        let mut out = Eff::default();
        out.join(past.clone());
        assert_eq!(out.sites, past.sites);
        assert!(Eff::default().adds_nothing());
    }

    /// Every row the checker prints with a wildcard (a capability bound's row in messages, fixes and
    /// `.iface` causes, `Narrowing::on`) reads back as the same atoms through the Core W row grammar.
    #[test]
    fn printed_wildcard_rows_read_back() {
        let excepts: [&[&str]; 3] = [&[], &["Log"], &["Log", "Stdout"]];
        let grounds = [
            Ground::ALL,
            Ground::NONE,
            Ground::of(&[GroundAtom::Halt]),
            Ground::of(&[GroundAtom::Diverge]).complement(),
        ];
        let others = [
            vec![],
            vec![Atom::named("Process"), Atom::Ground(GroundAtom::Halt)],
        ];
        for e in excepts {
            for g in grounds {
                for o in &others {
                    let rest = Atom::Rest {
                        except: e.iter().map(|x| x.to_string()).collect(),
                        ground: g,
                    };
                    let row: BTreeSet<Atom> = o.iter().cloned().chain([rest]).collect();
                    let need = Narrowing::Row(row.clone()).on("c");
                    let printed = (need.strip_prefix("`c: row "))
                        .and_then(|s| s.strip_suffix('`'))
                        .expect("a row requirement");
                    assert_eq!(parse_row(printed).as_ref(), Some(&row), "{printed}");
                }
            }
        }
    }
}
