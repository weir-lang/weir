//! Capability signatures and the bounds on them (R-Bound): what a capability looks like to
//! code that receives it (`CapSig`), the upper bound a caller's capability must meet
//! (`CapBound`, its component table and misses), and bound inference's constraints.

use super::*;

/// What a capability looks like to code that receives it (core.md §1.2).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CapSig {
    /// The effect, instantiated at `args` (its defaults filled, regions the code's own).
    pub effect: String,
    pub args: Vec<Ty>,
    pub role: Role,
    pub kinds: BTreeMap<String, Kind>,
    pub row: BTreeSet<Atom>,
    pub attrs: HandlerAttrs,
    /// The region an `Alloc`/`Free` capability serves.
    pub region: Option<String>,
    /// Whether the handler's state is portable (R-ShareCap): its fields are, and every token of
    /// its Δ_inst is.
    pub portable_state: bool,
    /// The handler declares no state (no fields), so its clauses see none and an exclusive
    /// receiver does not keep its token on one thread (R-ShareCap clauses 1, 6); in a bound, it
    /// admits such a handler's token (`portable`).
    pub stateless: bool,
    /// Every token of Δ_inst, at any depth, is `shared` with portable state, as a `shared` bound
    /// requires besides the receiver (R-Loan *Mode* clause 4): a stateless exclusive one is
    /// portable but still exclusive.
    pub inst_shared: bool,
    /// A clause or `finally` writes the state plainly, so the token stays on one thread
    /// (R-SharedState).
    pub writes_state: bool,
    /// A clause, or one of a Δ_inst token's, writes storage behind a type parameter that its
    /// state reaches. This code sees each such write where the token runs, wherever it goes;
    /// code a `portable` bound lets hand it to several threads does not (R-SharedState).
    pub writes_behind: bool,
    /// A suspending clause keeps a value across `resume` that may not move to another thread
    /// (its resume envelope admits no migration). Entered from another thread, the clause
    /// would return from `resume` on the `with`'s, so the token stays on one thread (R-ShareCap).
    pub pins_resume: bool,
    /// An S edge may move the task, with every frame it suspends, to another thread: the
    /// handler is `strict`, or a suspending clause may reach one, also through Δ_inst (R-Migrate).
    pub migrates: bool,
    /// What individual clauses do across a migration (R-Migrate); `None` when nothing.
    pub op_migration: Option<Box<OpMigration>>,
    /// A clause may reach a scheduling point, where other tasks may run (R-Loan clause 7).
    pub sched: bool,
    /// Entering a clause may leave an exclusive clause (its own or Δ_inst's) holding its receiver
    /// loan at a scheduling point, where another task may run (R-Loan clause 19).
    pub loan_sched: bool,
    /// What the effect's op signatures expose of a handler's clauses (R-Bound *Met when*).
    pub exposure: OpExposure,
}

/// Which of a handler's migration and dispatch facts a body can observe through an effect's op
/// signatures, at its instance: a clause holds or pins only what its op's arguments lend it, and
/// only a `held` parameter places a task where the handler dispatches it. A new
/// reader of dispatch, `holds_args` or `pins_args` at another op shape widens this in the same
/// change, or R-Bound admits a capability that reader then trusts (decision 5156).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OpExposure {
    /// Ops with an argument that may borrow storage, reach a region or carry a callback.
    pub lends: BTreeSet<String>,
    /// An op has a `held` parameter.
    pub dispatches: bool,
}

/// Per-op migration facts of a handler's clauses (R-Migrate), computed by `clause_precheck`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OpMigration {
    /// Ops whose clause may hold a borrow argument's referent across a migration point: the
    /// perform site checks that it is portable.
    pub holds_args: BTreeSet<String>,
    /// Ops whose clause holds what may not move while it runs a callback argument: the
    /// perform site checks that the callback does not move the task.
    pub pins_args: BTreeSet<String>,
    /// Ops whose clause may move the task on the path of an abort out of a callback argument,
    /// whose value it cannot see: the perform site checks what the callback's aborts carry
    /// (R-Migrate clause 10).
    pub aborts_args: BTreeSet<String>,
}

impl CapSig {
    /// The effect instance as written (`Cell<Int>`): what atoms, rows and messages name.
    pub(super) fn key(&self) -> String {
        fmt_effect(&self.effect, &self.args)
    }
    /// The capability's effect instance.
    pub(super) fn eff_atom(&self) -> EffAtom {
        EffAtom::instance(&self.effect, &self.args)
    }
    /// The capability's atom in an effect's row.
    pub(super) fn atom(&self) -> Atom {
        Atom::Named(self.eff_atom())
    }
    /// A capability parameter of `effect` instantiated at `args` takes this one: the same
    /// instance up to regions, which a caller pairs (R-Home) and the run time does not see.
    /// It is a capability of `effect<args>` up to regions: of that effect or one including it
    /// (`Alloc : Free`, design decision 52).
    pub(super) fn instance_of(&self, idx: &Index<'_>, effect: &str, args: &[Ty]) -> bool {
        idx.includes(&self.effect, effect) && Ty::same_up_to_regions(&self.args, args)
    }
    pub(super) fn edges(&self, shielded: bool) -> Edges {
        (self.kinds.values()).fold(Edges::default(), |acc, k| acc.union(op_edges(*k, shielded)))
    }
    /// R-ShareCap clause 1: an `excl` token is affine unless its handler has no state; a
    /// `shared` or stateless one is portable iff its state is, it writes its state only through
    /// synchronised cells (R-SharedState), and its clauses keep nothing that may not change
    /// threads across `resume`.
    pub(super) fn portable_token(&self) -> bool {
        (self.attrs.recv == Recv::Shared || self.stateless)
            && self.portable_state
            && !self.writes_state
            && !self.pins_resume
    }
    /// A `shared` receiver with a portable token and a Δ_inst of such tokens: what a `shared`
    /// bound admits (R-Loan *Mode* clause 4, `inst_shared`).
    pub(super) fn shared_portable(&self) -> bool {
        self.attrs.recv == Recv::Shared && self.portable_token() && self.inst_shared
    }
    /// Whether it meets a `shared` bound: a `shared` receiver whose state is portable and whose
    /// Δ_inst tokens are `shared`.
    fn meets_shared(&self) -> bool {
        self.attrs.recv == Recv::Shared && self.portable_state && self.inst_shared
    }
    /// Declaring the handler `shared` would make an exclusive token `shared` and portable: its
    /// state and Δ_inst are, and its clauses neither write the state plainly nor keep what may
    /// not change threads (R-ShareCap clause 1, R-SharedState). A diagnostic offers `shared`
    /// only then, and only where no field lends an `&mut` (`Checker::shared_would_port`).
    pub(super) fn shared_would_port(&self) -> bool {
        self.attrs.recv == Recv::Excl
            && self.portable_state
            && self.inst_shared
            && !self.writes_state
            && !self.pins_resume
    }
    /// Why `portable_token` fails, as diagnostics say it: each cause R-ShareCap clause 1 (and
    /// R-SharedState) names, never an exclusive receiver for a handler with no fields. `given`
    /// names the Δ_inst token that is not portable, where the caller knows it.
    pub(super) fn unportable_why(&self, given: Option<String>) -> String {
        let mut why = Vec::new();
        if self.attrs.recv == Recv::Excl && !self.stateless {
            why.push("its handler has fields and an exclusive receiver".to_string());
        }
        if self.writes_state {
            why.push("its clauses write its state plainly".to_string());
        } else if self.writes_behind && self.portable_state {
            // A Δ_inst token it is given that is not portable may be the writer.
            why.push("its clauses write what its state reaches through a type parameter".into());
        }
        if !self.portable_state {
            why.push(match (given, self.stateless) {
                (Some(g), _) => format!("it is given {g}"),
                (None, true) => "it is given a token that may not change threads".to_string(),
                (None, false) => {
                    "its fields, or a token it is given, may not change threads".to_string()
                }
            });
        }
        if self.pins_resume {
            why.push("a clause keeps a value across `resume` that may not change threads".into());
        }
        let rules = match self.writes_state || self.writes_behind && self.portable_state {
            true => "R-ShareCap, R-SharedState",
            false => "R-ShareCap",
        };
        format!("{}; {rules}", why.join(", and "))
    }
    /// Storage borrowed from the state may be read on another thread: the state is portable,
    /// and a `shared` receiver writes it only through synchronised cells (its plain writes stay
    /// on its token's thread, R-SharedState; an exclusive one's entries conflict with the
    /// borrow, R-Loan).
    pub(super) fn state_portable(&self) -> bool {
        self.portable_state && !(self.attrs.recv == Recv::Shared && self.writes_state)
    }
    pub(super) fn holds_args(&self, op: &str) -> bool {
        (self.op_migration.as_ref()).is_some_and(|m| m.holds_args.contains(op))
    }
    pub(super) fn pins_arg(&self, op: &str) -> bool {
        (self.op_migration.as_ref()).is_some_and(|m| m.pins_args.contains(op))
    }
    pub(super) fn aborts_arg(&self, op: &str) -> bool {
        (self.op_migration.as_ref()).is_some_and(|m| m.aborts_args.contains(op))
    }
    /// Whether the clause row may hold `diverge`.
    pub(super) fn may_diverge(&self) -> bool {
        (self.row.iter()).any(|a| a.admits(&Atom::Ground(GroundAtom::Diverge)))
    }
    /// Whether a capability of this signature has migration `v`.
    pub(super) fn has_migration(&self, v: &Via) -> bool {
        match v {
            Via::Resume => self.migrates,
            Via::HoldsArgs(op) => self.holds_args(op),
            Via::PinsArgs(op) => self.pins_arg(op),
            Via::AbortsArgs(op) => self.aborts_arg(op),
        }
    }
}

/// An upper bound on every capability a caller passes for a capability parameter (R-Bound): the
/// body is checked against it once; each component is at least as permissive as any it admits.
/// Beside the signature it holds `inside`, what the supplied capability's `with` is installed
/// inside the lifetime of: a relation to the call's other arguments, which no capability's
/// signature has, compared where the capability is supplied (`Supply::outside`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CapBound(pub(super) CapSig, pub(super) BTreeSet<Inside>);

/// The bound's row value as a requirement: `terminates` for `*\diverge`.
fn row_need(row: &BTreeSet<Atom>) -> Narrowing {
    if row.len() == 1 && row.contains(&Atom::terminates()) {
        Narrowing::Attr(BoundAttr::Terminates)
    } else {
        Narrowing::Row(row.clone())
    }
}

/// The meet of two clause rows: what both admit. Each holds at most one wildcard (`Rest`): two
/// meet as the wildcard of both exclusions and their common ground atoms.
fn row_meet(a: &BTreeSet<Atom>, b: &BTreeSet<Atom>) -> BTreeSet<Atom> {
    let mut out = BTreeSet::new();
    for (x, y) in [(a, b), (b, a)] {
        for p in x.iter().filter(|p| !matches!(p, Atom::Rest { .. })) {
            if y.iter().any(|q| q.admits(p)) {
                out.insert(p.clone());
            }
        }
    }
    for p in a {
        for q in b {
            if let (
                Atom::Rest { except, ground },
                Atom::Rest {
                    except: e,
                    ground: g,
                },
            ) = (p, q)
            {
                out.insert(Atom::Rest {
                    except: except.union(e).cloned().collect(),
                    ground: ground.intersect(*g),
                });
            }
        }
    }
    out
}

/// The most permissive kind conforming to `k` that takes none of edges `e` (`None` when no kind
/// does), trying ever stricter kinds (`kind_conforms` order). `linear` admits `tail`, which takes
/// no S edge (R-Sys, R-Conform clause 5).
pub(super) fn kind_without(k: Kind, e: Edges) -> Option<Kind> {
    let stricter = |c: &Kind| match c {
        Kind::Raise => Some(Kind::Terminal),
        Kind::Fallible => Some(Kind::Tail),
        Kind::Once => Some(Kind::Linear),
        Kind::Linear => Some(Kind::Tail),
        Kind::Tail | Kind::Terminal => None,
    };
    std::iter::successors(Some(k), stricter).find(|c| c.edges().intersect(e) == Edges::default())
}

impl CapBound {
    /// The bound that admits only `sig`, with nothing `inside`.
    pub(super) fn exact(sig: CapSig) -> Self {
        CapBound(sig, BTreeSet::new())
    }
    /// The bound that admits every handler of `base`'s effect: its declared kinds, and every
    /// other component at its most permissive value a handler can have (decision 139): an
    /// `Alloc`/`Free` clause never schedules or migrates (R-AllocNoSuspend); a suspending one
    /// migrates through its S edge.
    pub(super) fn top(mut base: CapSig) -> Self {
        base.row = BTreeSet::from([Atom::any()]);
        base.attrs.recv = Recv::Excl;
        base.attrs.policy = Policy::Strict;
        base.attrs.dispatch = Dispatch::Cross;
        base.attrs.fix = true;
        base.attrs.destr = Destr::Destruct;
        base.portable_state = false;
        base.stateless = false;
        base.inst_shared = false;
        base.writes_state = true;
        base.writes_behind = true;
        base.pins_resume = true;
        let calm = base.role.allocator();
        let ops = |keep: fn(Kind) -> bool| -> BTreeSet<String> {
            (base.kinds.iter())
                .filter(|(_, k)| !calm && keep(**k))
                .map(|(o, _)| o.clone())
                .collect()
        };
        // A `raise` op's clause may be `terminal`, which holds and pins on its perform site.
        let m = OpMigration {
            holds_args: ops(|_| true),
            pins_args: ops(|_| true),
            aborts_args: ops(|_| true),
        };
        // S-edge migration (`migrates`) is read only at S edges, which an effect whose ops are
        // all `raise`/`terminal`, or an allocator, never takes.
        base.migrates = true;
        base.op_migration = (m != OpMigration::default()).then(|| Box::new(m));
        base.sched = !calm;
        base.loan_sched = !calm;
        CapBound(base, BTreeSet::new())
    }
    /// The capability the body is checked against.
    pub(super) fn assumed(&self) -> &CapSig {
        &self.0
    }
    /// What the supplied capability's `with` is installed inside the lifetime of.
    pub(super) fn inside(&self) -> &BTreeSet<Inside> {
        &self.1
    }
    /// This bound met with `n`: each component the stricter of the two.
    pub(super) fn narrow(&self, n: &Narrowing) -> CapBound {
        self.clone().narrowed(n)
    }
    /// `narrow`, in place of this bound.
    pub(super) fn narrowed(self, n: &Narrowing) -> CapBound {
        let CapBound(mut s, mut inside) = self;
        match n {
            Narrowing::Kind(op, k) => {
                if let Some(cur) = s.kinds.get_mut(op)
                    && kind_conforms(*cur, *k)
                {
                    *cur = *k;
                }
            }
            Narrowing::Attr(BoundAttr::Any) => {
                s.attrs.policy = Policy::Any;
                s.migrates = false;
                s.op_migration = None;
            }
            Narrowing::Attr(BoundAttr::Unpinned) => {
                if let Some(m) = &mut s.op_migration {
                    m.pins_args.clear();
                    m.aborts_args.clear();
                    if **m == OpMigration::default() {
                        s.op_migration = None;
                    }
                }
            }
            // `stateless` is read only beside an exclusive receiver (`portable_token`), so a
            // bound keeps it only there: a bound that is `shared` and `portable` is one value
            // whichever narrowed first, and an exact `shared` signature with a portable token
            // (a root handler's) satisfies `portable` (`satisfies`, `render_bound`).
            Narrowing::Attr(BoundAttr::Shared) => {
                s.attrs.recv = Recv::Shared;
                s.stateless = false;
                s.portable_state = true;
                s.inst_shared = true;
            }
            // A portable token, whatever the receiver: a `shared` one with no plain write, or a
            // stateless exclusive one (R-ShareCap clause 1).
            Narrowing::Attr(BoundAttr::Portable) => {
                s.stateless = s.attrs.recv != Recv::Shared;
                s.portable_state = true;
                s.writes_state = false;
                s.writes_behind = false;
                s.pins_resume = false;
            }
            Narrowing::Attr(BoundAttr::Local) => s.attrs.dispatch = Dispatch::Same,
            Narrowing::Attr(BoundAttr::Quiet) => {
                s.sched = false;
                s.loan_sched = false;
            }
            Narrowing::Attr(BoundAttr::Movable) => s.attrs.fix = false,
            Narrowing::Attr(BoundAttr::Forget) => s.attrs.destr = Destr::Forget,
            Narrowing::Attr(BoundAttr::Terminates) => {
                s.row = row_meet(&s.row, &BTreeSet::from([Atom::terminates()]));
            }
            Narrowing::Row(r) => s.row = row_meet(&s.row, r),
            Narrowing::Inside(x) => _ = inside.insert(x.clone()),
        }
        CapBound(s, inside)
    }
    /// Whether this bound already requires `n`.
    pub(super) fn satisfies(&self, n: &Narrowing) -> bool {
        self.narrow(n) == *self
    }
    /// Whether this bound admits every capability `o`, one of the same effect at arguments of
    /// its own, does.
    pub(super) fn admits(&self, o: &CapBound) -> bool {
        self.violations(&o.0, true, None).is_empty() && self.1.is_subset(&o.1)
    }
    /// The components of this bound that `s` misses, each at the bound's value (R-Bound's
    /// component table, one comparison per row); the row only if `row`. The comparisons that
    /// read where `s` is supplied (`portable` of a token lent there, `inside`) ask `at`, which
    /// says why each misses and the fact that holds while it does; without `at` they compare
    /// signatures alone. Any other miss's fact is the supplied capability's own cause.
    pub(super) fn violations(&self, s: &CapSig, row: bool, at: Option<&dyn Supply>) -> Vec<Miss> {
        misses(&self.0, &self.1, s, row, at)
    }
    /// Narrowing a capability of signature `sig` by `n` changes what it admits: the bound
    /// `sig` is, narrowed by `n`, misses `sig` at the component `n` moves. Another component it
    /// misses says nothing of `n`: a `shared` receiver given a token that is not `shared` misses
    /// `shared` of the very bound it is, whose every fact would then hold with a cause it does
    /// not have, until a later round gave it one (decision 16532). A kind narrowing moves only
    /// `op`'s kind, read in place rather than on a copy: a fact of a trait capability names
    /// every op of a large effect (`Encoder`'s 31), and each of its causes asks this.
    pub(super) fn narrowing_matters(sig: &CapSig, n: &Narrowing) -> bool {
        match n {
            Narrowing::Kind(op, k) => (sig.kinds.get(op))
                .is_some_and(|&cur| kind_conforms(cur, *k) && !kind_conforms(*k, cur)),
            Narrowing::Attr(BoundAttr::Shared) => !sig.meets_shared(),
            Narrowing::Attr(BoundAttr::Portable) => !sig.portable_token() || sig.writes_behind,
            _ => (CapBound::exact(sig.clone()).narrowed(n))
                .violations(sig, true, None)
                .iter()
                .any(|(m, _)| {
                    !matches!(m, Narrowing::Attr(BoundAttr::Shared | BoundAttr::Portable))
                }),
        }
    }
}

/// `CapBound::violations` of the bound with signature `b` and `inside` list `inside`, read in
/// place: `CapBound::narrowing_matters` asks it of a signature no bound owns.
fn misses(
    b: &CapSig,
    inside: &BTreeSet<Inside>,
    s: &CapSig,
    row: bool,
    at: Option<&dyn Supply>,
) -> Vec<Miss> {
    let mut out: Vec<Miss> = Vec::new();
    let mut miss = |n: Narrowing, why| out.push((n, why));
    for (op, bk) in &b.kinds {
        if let Some(&sk) = s.kinds.get(op)
            && !kind_conforms(*bk, sk)
        {
            miss(Narrowing::Kind(op.clone(), *bk), None);
        }
    }
    if row && !row_within(&s.row, &b.row) {
        miss(row_need(&b.row), None);
    }
    if b.attrs.recv == Recv::Shared && !s.meets_shared() {
        miss(Narrowing::Attr(BoundAttr::Shared), None);
    } else if b.portable_token() && (!s.portable_token() || s.writes_behind) {
        miss(Narrowing::Attr(BoundAttr::Portable), None);
    } else if let Some(why) = at.filter(|_| b.portable_token()).and_then(|a| a.lent()) {
        // A token portable by its signature whose instance's fields borrow storage that
        // may not leave the thread where it is supplied (R-ShareCap).
        miss(Narrowing::Attr(BoundAttr::Portable), Some(why));
    }
    // Only the bound's effect's ops are performed through the parameter: a capability of an
    // effect including it (`Net : Tasks : Clock`) supplies others, whose clauses never run.
    // A clause holds or pins only what its op's arguments lend it: an op whose arguments
    // lend nothing exposes neither (decision 5156).
    let within = |f: fn(&OpMigration) -> &BTreeSet<String>, lent: bool| match (
        s.op_migration.as_deref().map(f),
        b.op_migration.as_deref().map(f),
    ) {
        (None, _) => true,
        (Some(x), y) => (x.iter())
            .filter(|op| b.kinds.contains_key(*op) && (!lent || b.exposure.lends.contains(*op)))
            .all(|op| y.is_some_and(|y| y.contains(op))),
    };
    let pins = !within(|m| &m.pins_args, true) || !within(|m| &m.aborts_args, true);
    // S-edge migration is read only at S edges, which a bound whose ops are all `tail`,
    // `fallible`, `raise` or `terminal` never takes.
    if (s.migrates && !b.migrates && b.edges(false).s)
            || !within(|m| &m.holds_args, true)
            // The bound already narrowed by `any` (`CapBound::satisfies`): narrowing sets these.
            || (pins && b.attrs.policy == Policy::Any && !b.migrates && b.op_migration.is_none())
    {
        miss(Narrowing::Attr(BoundAttr::Any), None);
    } else if pins {
        miss(Narrowing::Attr(BoundAttr::Unpinned), None);
    }
    // Dispatch says where a handler places the tasks its ops are handed; a bound whose ops
    // hand it none (an allocator's, R-AllocNoSuspend, decision 4376; `Throw`'s) leaves it
    // unobservable, so `local` asks nothing there.
    if b.attrs.dispatch == Dispatch::Same
        && s.attrs.dispatch == Dispatch::Cross
        && b.exposure.dispatches
    {
        miss(Narrowing::Attr(BoundAttr::Local), None);
    }
    if (s.sched && !b.sched) || (s.loan_sched && !b.loan_sched) {
        miss(Narrowing::Attr(BoundAttr::Quiet), None);
    }
    if s.attrs.fix && !b.attrs.fix {
        miss(Narrowing::Attr(BoundAttr::Movable), None);
    }
    if s.attrs.destr != Destr::Forget && b.attrs.destr == Destr::Forget {
        miss(Narrowing::Attr(BoundAttr::Forget), None);
    }
    for x in inside {
        if let Some(why) = at.and_then(|a| a.outside(x)) {
            miss(Narrowing::Inside(x.clone()), Some(why));
        }
    }
    out
}

/// A component of a bound a supplied capability misses, at the bound's value, with why and the
/// fact that holds while it does where the place it is supplied decides it (`Supply`).
pub(super) type Miss = (Narrowing, Option<(String, Fact)>);

/// What a bound's components read of where a capability is supplied, beside its signature
/// (R-Bound's table, *Met when*): the call's other arguments and the storage its token reaches.
pub(super) trait Supply {
    /// Why the supplied token, portable by its signature, may not leave this thread here.
    fn lent(&self) -> Option<(String, Fact)>;
    /// Why the supplied capability's `with` is not inside `x`'s lifetime here.
    fn outside(&self, x: &Inside) -> Option<(String, Fact)>;
}

/// What a code unit's bounds must give (R-Bound): a component of capability parameter `i`, or
/// of the handler's answer bound or resume envelope.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Need {
    Cap(usize, Narrowing),
    Iface(IfaceStep),
}

/// A constraint on a unit's bounds, with the failure that emitted it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Constraint {
    pub(super) need: Need,
    pub(super) rule: Rule,
    pub(super) span: Span,
    pub(super) msg: String,
    /// R-Edge, W-ExplicitDrop: the value a guard would cover instead (`Diag::unguarded`).
    pub(super) unguarded: Option<Unguarded>,
    /// R-Migrate: the parameter whose bound admits the migrating handler (`Diag::admits`).
    pub(super) admits: Option<Box<Admits>>,
    /// Where a failure this constraint causes is blamed instead (`Diag::relocate`).
    pub(super) relocate: Option<Box<Declare>>,
    /// For an R-Bound, the failure it comes down to through supplied bounds (`Diag::root`).
    pub(super) root: Option<Box<BoundRoot>>,
}

impl Constraint {
    /// `R-Edge: <the failure's message>`; its position is the note's that carries it.
    pub(super) fn provenance(&self) -> String {
        format!("{}: {}", self.rule, self.msg)
    }
    /// `provenance` of the failure it comes down to through supplied bounds (`BoundRoot`).
    pub(super) fn innermost(&self) -> String {
        match &self.root {
            Some(r) => format!("{}: {}", r.rule, r.msg),
            None => self.provenance(),
        }
    }
    /// The failure as a link of the causal chain of the diagnostic it constrains.
    pub(super) fn link(&self) -> Link {
        Link {
            span: self.span,
            rule: self.rule,
            msg: self.msg.clone(),
            unguarded: self.unguarded.clone(),
        }
    }
}

/// What a body instance is checked under (R-Bound): capability parameter bounds and, for a
/// handler, its answer bound and resume envelope, with the constraints that narrowed them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct UnitBounds {
    pub(super) caps: Vec<CapBound>,
    pub(super) answer: AnswerKind,
    pub(super) resume: ResumeEnv,
    pub(super) why: Vec<Constraint>,
}

impl UnitBounds {
    pub(super) fn new(caps: Vec<CapBound>) -> Self {
        UnitBounds {
            caps,
            answer: ANSWER_TOP,
            resume: ResumeEnv::TOP,
            why: Vec::new(),
        }
    }
    /// Whether the bounds already require `n`.
    pub(super) fn satisfies(&self, n: &Need) -> bool {
        match n {
            Need::Cap(i, n) => self.caps.get(*i).is_none_or(|b| b.satisfies(n)),
            Need::Iface(s) => s.apply((self.answer, self.resume)).is_none(),
        }
    }
    /// Bᵢ₊₁ = Bᵢ ⊓ ⋀C: the bounds met with every constraint of `cs`; the ones that narrowed
    /// something are kept as provenance. Returns whether anything narrowed.
    pub(super) fn meet(&mut self, cs: Vec<Constraint>) -> bool {
        let new: Vec<Constraint> = (cs.into_iter())
            .filter(|c| !self.satisfies(&c.need))
            .collect();
        let narrowed = !new.is_empty();
        // Each constraint not yet kept, found by hash: a unit narrowed over many rounds keeps
        // many.
        let fresh: Vec<bool> = {
            let mut have: crate::fxhash::FxSet<&Constraint> = self.why.iter().collect();
            new.iter().map(|c| have.insert(c)).collect()
        };
        for (c, fresh) in new.into_iter().zip(fresh) {
            match &c.need {
                Need::Cap(i, n) => self.caps[*i] = self.caps[*i].narrow(n),
                Need::Iface(s) => {
                    if let Some(ar) = s.apply((self.answer, self.resume)) {
                        (self.answer, self.resume) = ar;
                    }
                }
            }
            if fresh {
                self.why.push(c);
            }
        }
        narrowed
    }
}

impl fmt::Display for CapSig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kinds: Vec<String> = (self.kinds.iter())
            .map(|(o, k)| format!("{o}: {k}"))
            .collect();
        write!(f, "{} {{{}}}", self.key(), kinds.join(", "))?;
        if !self.row.is_empty() {
            let row: Vec<String> = self.row.iter().map(Atom::to_string).collect();
            write!(f, " row {{{}}}", row.join(", "))?;
        }
        Ok(())
    }
}

/// `shield { … }` turns `once` suspensions into `linear` ones for capabilities bound outside it.
pub(super) fn op_edges(k: Kind, shielded: bool) -> Edges {
    let mut e = k.edges();
    if shielded && k == Kind::Once {
        e.a = false;
    }
    e
}

/// The most permissive answer bound for a `with`: the clauses assume nothing of its body's type.
pub(super) const ANSWER_TOP: AnswerKind = AnswerKind {
    destr: Destr::Linear,
    copy: false,
    portable: false,
    quiet: false,
};

/// Each capability parameter's name with the signature it is checked against.
pub(super) fn assumed_caps(params: &[CapParam], bounds: &[CapBound]) -> Vec<(String, CapSig)> {
    (params.iter())
        .map(|p| p.name.clone())
        .zip(bounds.iter().map(|b| b.assumed().clone()))
        .collect()
}
