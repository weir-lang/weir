//! Summaries: what a unit tells its callers (`InstSummary`, `CallbackSummary`, the node marks),
//! what a handler's clauses tell each `with` (`HandlerIface`, `WithFacts`), what a clause check
//! hands out, and the optimistic summary of a unit not checked yet.

use super::*;

/// What the code checked so far did with one node, on any path (`NodeFacts::marks`). A summary is
/// these marks projected onto the nodes its users can name, each instantiated by renaming
/// (research/run-order.md §4.3): a callee's or closure's parameters' referents, a handler's
/// fields' referents and the owners its state holds, a clause's perform-site frame.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Marks {
    /// A value reaching it is held across a migration point, or handed to a child that may
    /// start on another thread, with the facts of those points (R-Migrate).
    pub(super) held: Option<Fact>,
    /// The backing of an owner it is, holds or borrows runs here: an allocation through it, a
    /// release (R-Owner clause 5).
    pub(super) backed: bool,
    /// The capability instances, by uid, a loan of which is held where that backing runs:
    /// unseen code a caller supplies, as a callback is (`LoanSite::Backing`, R-Loan clause 12).
    pub(super) backed_loans: VecSet<(usize, Hold)>,
    /// It is read on another strand while a `with` body may run, first here (R-Spawn clause 21).
    pub(super) beside: Option<Span>,
    /// The same by a branch of a `par`, which the loans of what the fields borrow hold the body
    /// to, but for the storage of a region (R-Par clause 4).
    pub(super) branched: Option<Span>,
}

impl Marks {
    pub(super) fn join(&mut self, o: &Marks) {
        if let Some(f) = &o.held {
            self.held
                .get_or_insert_with(Fact::new)
                .extend(f.iter().cloned());
        }
        self.backed |= o.backed;
        self.backed_loans.union(o.backed_loans.clone());
        self.beside = self.beside.or(o.beside);
        self.branched = self.branched.or(o.branched);
    }
    /// `held` as a summary states it: why, `Fixed` when recorded with no cause, empty when not.
    pub(super) fn held_why(&self) -> Fact {
        self.held.as_ref().map(held).unwrap_or_default()
    }
    /// The same marks with the held fact's causes renamed by `f`; every other mark names no
    /// capability parameter by index (destructured, so a new one is renamed or kept on purpose).
    pub(super) fn map_held(&self, f: &dyn Fn(&Fact) -> Fact) -> Marks {
        let Marks {
            held,
            backed,
            backed_loans,
            beside,
            branched,
        } = self;
        Marks {
            held: held.as_ref().map(f),
            backed: *backed,
            backed_loans: backed_loans.clone(),
            beside: *beside,
            branched: *branched,
        }
    }
}

/// What handler code (its clauses, or its `finally`) did with the nodes its `with` names: what
/// the fields borrow (`Ctx::self_deps`) and, per field by position, the backings an owner it
/// holds brought (`Ctx::self_backs`), which the `with` instantiates with its constructor
/// arguments as a call instantiates a callee's `holds_params` and `enters_backings`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct StateMarks {
    pub(super) fields: Marks,
    pub(super) owners: BTreeMap<usize, Marks>,
}

impl StateMarks {
    pub(super) fn join(&mut self, o: &StateMarks) {
        self.fields.join(&o.fields);
        for (i, m) in &o.owners {
            self.owners.entry(*i).or_default().join(m);
        }
    }
    /// The same marks with the held facts' causes renamed by `f`.
    pub(super) fn map_held(&self, f: &dyn Fn(&Fact) -> Fact) -> StateMarks {
        StateMarks {
            fields: self.fields.map_held(f),
            owners: (self.owners.iter())
                .map(|(i, m)| (*i, m.map_held(f)))
                .collect(),
        }
    }
    /// Both code units' marks: the clauses' and `finally`'s, the latter's first.
    pub(super) fn both(&self, fin: &StateMarks) -> StateMarks {
        let mut m = fin.clone();
        m.join(self);
        m
    }
    /// The fields whose owners' backings this code runs (`enters_backings` of a callee).
    pub(super) fn backed_owners(&self) -> BTreeSet<usize> {
        (self.owners.iter())
            .filter(|(_, m)| m.backed)
            .map(|(i, _)| *i)
            .collect()
    }
    /// The fields whose owners this code holds across a migration point, each with why
    /// (`holds_params` of a callee).
    pub(super) fn held_owners(&self) -> BTreeMap<usize, Fact> {
        (self.owners.iter())
            .map(|(i, m)| (*i, m.held_why()))
            .filter(|(_, why)| !why.is_empty())
            .collect()
    }
}

/// The fact that a value of type `ty` lacks an answer-bound component: removable by narrowing
/// by `s` if `ty` is an enclosing handler's abstract answer.
pub(super) fn answer_cause(ty: &Ty, s: IfaceStep) -> Fact {
    match ty {
        Ty::Answer(_) => Fact::from([Cause::Iface(s)]),
        _ => fixed(),
    }
}

/// Fact `f` over capability parameters `uids` as a summary states it: parameter causes by index,
/// any other cause `Fixed`.
pub(super) fn param_fact(f: &Fact, uids: &[usize]) -> Fact {
    let at = |u: &usize| uids.iter().position(|v| v == u);
    (f.iter())
        .map(|c| match c {
            Cause::Cap(u, n) => at(u).map_or(Cause::Fixed, |i| Cause::Cap(i, n.clone())),
            Cause::Moves(u, v) => at(u).map_or(Cause::Fixed, |i| Cause::Moves(i, v.clone())),
            Cause::Iface(_) | Cause::Fixed => Cause::Fixed,
        })
        .collect()
}

/// The capability parameters (uids `uids`, by index) whose receiver loan `e` may hold at a
/// scheduling point, each with its fact as a summary states it (`InstSummary::holds_loans`). A
/// hold caused by the instance's own scheduling clause (`quiet`) is left out: a call enters the
/// capability it supplies, which holds that one again (`CapInfo::hold_loans`).
pub(super) fn param_holds(e: &Eff, uids: &[usize]) -> BTreeMap<usize, Fact> {
    (uids.iter().enumerate())
        .filter(|(_, u)| e.held.contains(u))
        .map(|(i, &u)| {
            let own = Cause::Cap(u, Narrowing::Attr(BoundAttr::Quiet));
            let why: Fact = (e.held_why(u).into_iter()).filter(|c| *c != own).collect();
            (i, param_fact(&why, uids))
        })
        .filter(|(_, why)| !why.is_empty())
        .collect()
}

/// Summary fact `f` at a call that supplies `got`: the causes that still hold, as the supplied
/// capabilities' own (R-Bound). Empty when the fact does not hold there.
pub(super) fn supplied(f: &Fact, got: &[CapInfo]) -> Fact {
    let mut out = Fact::new();
    for c in f {
        supplied_cause(c, &|i| got.get(i), &mut out);
    }
    out
}

/// Cause `c` of a summary fact where capability parameter `i` is supplied `got(i)`, added to
/// `out`: kept, as the supplied capability's own causes, only where that capability has the
/// component (`CapBound::narrowing_matters`) or the migration (`CapSig::has_migration`);
/// `Fixed` for a parameter nothing is supplied for and for a cause no supply decides. A call's,
/// a `destroy`'s and a `with`'s one
/// instantiation (R-Bound, *Instantiation*).
pub(super) fn supplied_cause<'a>(
    c: &Cause,
    got: &dyn Fn(usize) -> Option<&'a CapInfo>,
    out: &mut Fact,
) {
    match c {
        Cause::Cap(i, n) => match got(*i) {
            Some(g) if CapBound::narrowing_matters(&g.sig, n) => out.extend(g.cause(n.clone())),
            Some(_) => {}
            None => {
                out.insert(Cause::Fixed);
            }
        },
        Cause::Moves(i, v) => match got(*i) {
            Some(g) if g.sig.has_migration(v) => out.extend(g.moves(v.clone())),
            Some(_) => {}
            None => {
                out.insert(Cause::Fixed);
            }
        },
        Cause::Iface(_) | Cause::Fixed => {
            out.insert(Cause::Fixed);
        }
    }
}

/// The A edges of effect `e` over capability parameters `uids` as a summary states them
/// (`InstSummary::aborts`): per parameter, the op components its causes name. When some cause
/// names no op of a parameter, the abort may be through any of them: each is `Fixed`.
pub(super) fn abort_facts(e: &Eff, uids: &[usize]) -> BTreeMap<usize, Fact> {
    let why = e.aborts_why(|_| true);
    let of_op = |c: &Cause| match c {
        Cause::Cap(u, n @ Narrowing::Kind(..)) => {
            (uids.iter().position(|v| v == u)).map(|i| (i, Cause::Cap(i, n.clone())))
        }
        _ => None,
    };
    let coarse = why.iter().any(|c| of_op(c).is_none());
    let mut out: BTreeMap<usize, Fact> = BTreeMap::new();
    if coarse {
        out.extend((0..uids.len()).map(|i| (i, fixed())));
    } else {
        for (i, c) in why.iter().filter_map(of_op) {
            out.entry(i).or_default().insert(c);
        }
    }
    out
}

/// The S edges of effect `e` over capability parameters `uids`, bounded by `bounds`, as a summary
/// states them (`InstSummary::pauses`). Every S edge is through an op of the capability it is
/// taken to (`Eff::take`), so none is left out; an op its bound has at a kind with none pauses
/// under no supply.
pub(super) fn pause_ops(
    e: &Eff,
    uids: &[usize],
    bounds: &[CapBound],
) -> BTreeMap<usize, BTreeSet<String>> {
    // Not each of `Eff::resumes`: a task handed over keeps its own there (`Eff::handed_task`).
    debug_assert!(
        !e.edges().s || uids.iter().any(|&u| !e.pauses(u).is_empty()),
        "an S edge through no op"
    );
    (uids.iter().zip(bounds).enumerate())
        .map(|(i, (&u, b))| {
            let mut ops = e.pauses(u);
            ops.retain(|op| b.assumed().kinds.get(op).is_some_and(|k| k.suspends()));
            (i, ops)
        })
        .filter(|(_, ops)| !ops.is_empty())
        .collect()
}

/// What a function does with one callback parameter. Equality ignores where each pin is: a
/// position names the note a caller's R-Migrate prints, and a pin passed on from a callee
/// names a position in the callee, which an edit there moves (decision 325).
#[derive(Clone, Debug)]
pub(super) struct CallbackSummary {
    /// Edges R-Edge admits where the callback runs (R-Envelope).
    pub(super) env: Edges,
    /// (its capability parameter, the function's), by index: some call hands it that one there,
    /// or, for none, one the function or code it hands the callback to makes itself. What a
    /// closure holds of its own, it holds of what is supplied there (`Checker::handed_on`).
    pub(super) given: BTreeSet<(usize, Option<usize>)>,
    /// Each call of the callback where the body holds something that may not move, in order,
    /// with why and its fact (`param_fact`): a closure supplied for it may not move the task
    /// there (R-Migrate).
    pub(super) pinned: Vec<(Span, String, Fact)>,
    /// Parameters, by index, whose referent (or a callback's captures) the body holds across a
    /// call of the callback, or hands it there (`pin_handed`).
    pub(super) holds: BTreeSet<usize>,
    /// The body hands the callback some of what `pinned` says may not move, not only holds it
    /// beside the call: a closure may not move the task by a handler it installs either, which
    /// moves its own frames alone.
    pub(super) handed: bool,
    /// The type parameters of which the body hands it values, or a borrow of one, that may move
    /// where the type supplied may.
    pub(super) handed_of: BTreeSet<String>,
    /// Some call of the callback runs under a lock (`with_lock`, R-Envelope clause 8): a
    /// closure supplied for it reaches no scheduling point and does not migrate the task, even
    /// through a handler it installs.
    pub(super) locked: bool,
    /// Why code on the path of an abort out of the closure supplied for it may move the task
    /// (`param_fact`; empty when none does): the caller judges what that closure's aborts carry
    /// (R-Migrate clause 10, held aborts).
    pub(super) aborts_held: Fact,
    /// Capability parameters, by index, whose tasks call it: a closure supplied for it takes
    /// edges only to the instance supplied for one of them (R-Held clause 8).
    pub(super) tasks: BTreeSet<usize>,
    /// A task of an executor the body installs itself calls it: a closure supplied for it,
    /// which cannot name that executor, takes no edge (R-Held clause 8).
    pub(super) task_local: bool,
    /// (its capability parameter, the function's), by index: a call hands it that one there. A
    /// closure that suspends on its own as cleanup does on the instance supplied for the
    /// function's (`Eff::cleanup_on`).
    pub(super) cleanup_on: BTreeSet<(usize, usize)>,
    /// Some call runs as cleanup on an abort: all the closure suspends on, it does as cleanup.
    pub(super) in_cleanup: bool,
    /// Its capability parameters, by index, a closure supplied for it may not suspend on as
    /// cleanup (`Pin::quiet`).
    pub(super) quiet: BTreeSet<usize>,
    /// Signature regions that instances the body makes itself and hands it write (`Pin::puts`):
    /// the closure supplied runs their clauses, so its captures may not reach them (R-Spawn
    /// clause 26). What one the caller supplies writes, that caller judges; and where `given` says
    /// none, so does what the function's own capabilities write, whose clause may be the giver.
    pub(super) given_puts: BTreeSet<Storage>,
}

impl PartialEq for CallbackSummary {
    fn eq(&self, o: &Self) -> bool {
        let CallbackSummary {
            env,
            given,
            pinned,
            holds,
            handed,
            handed_of,
            locked,
            aborts_held,
            tasks,
            task_local,
            cleanup_on,
            in_cleanup,
            quiet,
            given_puts,
        } = self;
        *env == o.env
            && *given == o.given
            && pinned.len() == o.pinned.len()
            && (pinned.iter().zip(&o.pinned)).all(|((_, m, f), (_, n, g))| m == n && f == g)
            && *holds == o.holds
            && *handed == o.handed
            && *handed_of == o.handed_of
            && *locked == o.locked
            && *aborts_held == o.aborts_held
            && *tasks == o.tasks
            && *task_local == o.task_local
            && *cleanup_on == o.cleanup_on
            && *in_cleanup == o.in_cleanup
            && *quiet == o.quiet
            && *given_puts == o.given_puts
    }
}

impl Eq for CallbackSummary {}

/// What callers of a function must know about its body instance; facts are over the capability
/// parameters (`param_fact`). Equality decides whether callers are checked again (core.md §3.7,
/// *Rounds*) and ignores `why`: a recursive unit's R-Bound quotes its previous round's.
#[derive(Clone, Debug, Eq)]
pub(super) struct InstSummary {
    /// One per parameter; `Some` for callback parameters.
    pub(super) callbacks: Vec<Option<CallbackSummary>>,
    /// The body may move the running task, with the caller's frames, to another thread
    /// (R-Migrate). Empty when it never does.
    pub(super) migrates: Fact,
    /// Capability parameters, by index, the body may abort through, each with the ops it may
    /// abort through: causes `Cap(i, Kind(op, k))`, or `Fixed` for any op (an abort whose cause
    /// names no op). A call takes an A edge through a capability only if one of these ops is
    /// supplied at an aborting kind (R-Edge). Absent when it never does.
    pub(super) aborts: BTreeMap<usize, Fact>,
    /// Capability parameters, by index, the body may pause through, each with the ops it may do
    /// so by (`Eff::pauses`): a call or `destroy` takes an S edge through a capability only if one
    /// of these ops is supplied at a kind with one (R-Call clause 2). Absent when it never does.
    pub(super) pauses: BTreeMap<usize, BTreeSet<String>>,
    /// Parameters, by index, whose referent the body may hold across a migration point, with
    /// its fact: the caller's argument must be portable (R-Migrate).
    pub(super) holds_params: BTreeMap<usize, Fact>,
    /// Parameters, by index, that are, hold or borrow a region owner the body allocates
    /// through or releases (R-Owner clause 5): it enters the backing their argument brings,
    /// which the body does not see, so a call enters the argument's backings (R-Loan, R-Migrate).
    pub(super) enters_backings: BTreeSet<usize>,
    /// Capability parameters, by index, whose state the result or an `&mut` store may borrow
    /// (R-Escape, R-Store, R-Loan).
    pub(super) borrows_caps: BTreeSet<usize>,
    /// Capability parameters, by index, whose instance the result holds without borrowing its
    /// state: a region owner built over them (R-Escape).
    pub(super) holds_caps: BTreeSet<usize>,
    /// Code taking edges the body hands to a suspending op of a capability parameter (by index),
    /// whose `with` the handlers it takes them to must enclose (R-Envelope clause 13).
    pub(super) kept: BTreeSet<Kept>,
    /// Capability parameters, by index, whose suspending clauses (or Δ_inst's) the body's
    /// cleanup on an abort may run (`Eff::cleanup_on`, R-FrameAlloc clause 8).
    pub(super) cleanup_on: BTreeSet<usize>,
    /// Ghost `get⟨r⟩` atoms in the signature's regions (`_`, and owner parameters by name),
    /// instantiated at a call like the parameter types (R-DropRow: `get` through callees).
    pub(super) gets: BTreeSet<String>,
    /// Signature regions whose storage the body writes, instantiated at a call like `gets`
    /// (R-Spawn, R-Par: a write through a callee races a cross-thread child as one written here).
    pub(super) puts: BTreeSet<Storage>,
    /// The body may reach a scheduling point (R-Loan). Empty when it never does.
    pub(super) sched: Fact,
    /// Capability parameters, by index, whose exclusive clause the body may leave holding its
    /// receiver loan at a scheduling point (`Eff::held`: a callback argument that reaches one),
    /// with its fact: a `quiet` bound refuses it (R-Loan clause 19).
    pub(super) holds_loans: BTreeMap<usize, Fact>,
    /// Capability parameters, by index, whose own token the body holds across a migration by
    /// that capability alone, with the migration's fact: a call supplying one that migrates so
    /// checks that its token may move to another thread (R-Migrate).
    pub(super) holds_tokens: BTreeMap<usize, Fact>,
    /// Capability parameters, by index, whose `Free` takes back a frame chunk the body holds
    /// across a move of that frame (an `Alloc`), with the move's fact: a call where it moves
    /// checks the `Free` of the capability it supplies (R-Migrate clause 2, R-FrameAlloc).
    pub(super) holds_frames: BTreeMap<usize, Fact>,
    /// Capability parameters, by index, an abort through which code on its path (a guard, a
    /// crossed `finally`) carries across a move of the task a value only the code supplying the
    /// capability sees (a `fallible` clause's `abort` value), with the move's fact: a call where
    /// it moves checks what an abort through the capability it supplies carries (R-Migrate).
    pub(super) holds_aborts: BTreeMap<usize, Fact>,
    /// Capability parameters, by index, the body enters, and callback parameters it calls, beside
    /// what writes region storage, one of the two in a task that may run on another thread: a
    /// call checks that what it supplies for each reaches nothing those write (R-Spawn clause 28).
    pub(super) beside_tasks: BesideTasks,
    pub(super) loans: Loans,
    /// The bound each supplied capability must satisfy (R-Bound), and the constraints that
    /// narrowed them.
    pub(super) bounds: Vec<CapBound>,
    pub(super) why: Vec<Constraint>,
    /// A handler's body instance: what its `with`s must supply besides Δ_inst.
    pub(super) handler: Option<HandlerIface>,
    /// `&mut` parameters, by index, and the fields of their pointees the body may write
    /// (R-Footprint); a parameter absent writes none.
    pub(super) writes: BTreeMap<usize, Footprint>,
    /// `&mut` parameters, by index, behind which the body may change a shape (R-Footprint
    /// clause 4): a call retires the variant nodes of what it hands them.
    pub(super) moves: BTreeSet<usize>,
    /// Parameters, by index, that may be written through, each with the parameters whose
    /// storage what it points to may borrow where the body leaves, itself where the body stores
    /// in one part of what it brings a borrow of another (R-Store clause 18): a call stores no
    /// other argument there (clause 4). One not of a plain type (`Index::plain_through_shared`)
    /// has every other. One absent may come to hold anything, as every one of a summary read from
    /// an interface may.
    pub(super) gains: BTreeMap<usize, BTreeSet<usize>>,
    /// Parameters, by index, in no part of what they bring the body stores a borrow of another,
    /// though `gains` says by their type that one in a mutex may be: what drop glue, whose caller
    /// sees no call, asks of a callee (clause 19). None of a summary read from an interface.
    pub(super) unstored: BTreeSet<usize>,
    /// Parameters, by index, whose own storage the result may borrow though its type is a type
    /// parameter's: the body stored a borrow of it in such a value, where an op lent it.
    pub(super) returned: BTreeSet<usize>,
    /// A handler's ops, with each parameter in one part of what it brings its clause may store
    /// a borrow of another (R-Store clause 18): what `gains` says of a function's own. `None`:
    /// its clauses or `finally` may store so in what its fields bring.
    pub(super) within: BTreeSet<Option<(String, usize)>>,
    /// Type parameters, by name, a value the body (a handler's clauses and `finally`) destroys
    /// may hold: an undeclared `drops` bound is checked at a call only for these (R-TypeBound),
    /// and at a canonical declaration against the trait row (R-Canon clause 11).
    pub(super) destroys: BTreeSet<String>,
    /// Type parameters with undeclared `drops` bounds whose values the body writes into raw
    /// storage, with that storage's regions (over the signature's): an instance must be
    /// reclaimable by those regions' `free` alone (R-TypeBound clause 9).
    pub(super) stores: BTreeMap<String, BTreeSet<String>>,
    /// A handler's type parameters among `destroys` with undeclared `drops` bounds that its
    /// clauses and `finally` hand to code with a pool of its own (a callee or handler through
    /// its `drops` bound, drop glue, a canonical handler resolved there), each with
    /// the capability parameters every such pool holds: R-Canon clause 11 meets the trait row
    /// with them. A function's undeclared parameter has the empty pool whatever destroys it, so
    /// its summary keeps none.
    pub(super) destroy_pools: BTreeMap<String, BTreeSet<String>>,
}

impl PartialEq for InstSummary {
    fn eq(&self, o: &Self) -> bool {
        let InstSummary {
            callbacks,
            migrates,
            aborts,
            pauses,
            holds_params,
            enters_backings,
            borrows_caps,
            holds_caps,
            kept,
            cleanup_on,
            gets,
            puts,
            sched,
            holds_loans,
            holds_tokens,
            holds_frames,
            holds_aborts,
            beside_tasks,
            loans,
            bounds,
            why: _,
            handler,
            writes,
            moves,
            gains,
            unstored,
            returned,
            within,
            destroys,
            stores,
            destroy_pools,
        } = self;
        *callbacks == o.callbacks
            && *migrates == o.migrates
            && *pauses == o.pauses
            && *aborts == o.aborts
            && *holds_params == o.holds_params
            && *enters_backings == o.enters_backings
            && *borrows_caps == o.borrows_caps
            && *holds_caps == o.holds_caps
            && *kept == o.kept
            && *cleanup_on == o.cleanup_on
            && *gets == o.gets
            && *puts == o.puts
            && *sched == o.sched
            && *holds_loans == o.holds_loans
            && *holds_tokens == o.holds_tokens
            && *holds_frames == o.holds_frames
            && *holds_aborts == o.holds_aborts
            && *beside_tasks == o.beside_tasks
            && *loans == o.loans
            && *bounds == o.bounds
            && *handler == o.handler
            && *writes == o.writes
            && *moves == o.moves
            && *gains == o.gains
            && *unstored == o.unstored
            && *returned == o.returned
            && *within == o.within
            && *destroys == o.destroys
            && *stores == o.stores
            && *destroy_pools == o.destroy_pools
    }
}

/// The fields an installation reads of the canonical implementations it resolves. The
/// installation itself reads the trait bound, not the implementing clauses' other facts.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct PoolFacts<'a> {
    pub(super) destroys: &'a BTreeSet<String>,
    pub(super) stores: &'a BTreeMap<String, BTreeSet<String>>,
    pub(super) destroy_pools: &'a BTreeMap<String, BTreeSet<String>>,
}

impl InstSummary {
    pub(super) fn pools(&self) -> PoolFacts<'_> {
        PoolFacts {
            destroys: &self.destroys,
            stores: &self.stores,
            destroy_pools: &self.destroy_pools,
        }
    }

    pub(super) fn lends(&self) -> bool {
        self.handler.as_ref().is_some_and(|h| {
            h.facts
                .results
                .values()
                .any(|r| r.state || r.deps || r.inst)
        })
    }
}

impl InstSummary {
    /// Whether two summaries are the same value, provenance included: a check may report what
    /// `why` and the callbacks' pins say (as notes), which `==`, the rounds' cutoff, ignores.
    pub(super) fn identical(&self, o: &Self) -> bool {
        let pins = |a: &Option<CallbackSummary>, b: &Option<CallbackSummary>| match (a, b) {
            (Some(a), Some(b)) => (a.pinned.iter().zip(&b.pinned)).all(|(x, y)| x.0 == y.0),
            _ => true,
        };
        self == o
            && self.why == o.why
            && (self.callbacks.iter().zip(&o.callbacks)).all(|(a, b)| pins(a, b))
    }
    /// `holds_loans` at a call that supplies `got`: each instance whose receiver loan the callee
    /// may hold at a scheduling point, with the fact that it does there; `e` holds them.
    pub(super) fn hold_loans_at(&self, got: &[CapInfo], e: &mut Eff) {
        for (i, why) in &self.holds_loans {
            let f = supplied(why, got);
            if let Some(g) = got.get(*i).filter(|_| !f.is_empty()) {
                e.hold(g.uid, f);
            }
        }
    }
    /// The ops of capability parameter `i` the body may abort through (`aborts`); `None` for
    /// any op.
    pub(super) fn abort_ops(&self, i: usize) -> Option<BTreeSet<&str>> {
        let mut ops = BTreeSet::new();
        for c in self.aborts.get(&i).into_iter().flatten() {
            match c {
                Cause::Cap(_, Narrowing::Kind(op, _)) => ops.insert(op.as_str()),
                _ => return None,
            };
        }
        Some(ops)
    }
}

/// The type of a handler's `with`s as its clauses see it (R-Clause's τ_R): fixed by the first
/// clause value that reaches the `with`, else open, of the kinds its answer bound assumes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Answer {
    Fixed(Ty, Span),
    Open(AnswerKind),
}

impl Answer {
    /// The type the clauses and `finally` are checked at.
    pub(super) fn ty(&self) -> Ty {
        match self {
            Answer::Fixed(t, _) => t.clone(),
            Answer::Open(k) => Ty::Answer(*k),
        }
    }
}

/// What the clauses of a handler checked once assume of each `with`, besides Δ_inst's bounds,
/// and what they tell it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct HandlerIface {
    pub(super) answer: Answer,
    pub(super) resume: ResumeEnv,
    pub(super) facts: std::sync::Arc<WithFacts>,
}

impl HandlerIface {
    /// What the clauses assume of each `with`'s body (R-Clause), as the steps a body may lack:
    /// of an open answer, each component its bound demands; of every body, each edge, the
    /// migration and the divergence the resume envelope excludes.
    pub(super) fn assumed(&self) -> Vec<IfaceStep> {
        use IfaceStep::*;
        let mut out = Vec::new();
        if let Answer::Open(k) = &self.answer {
            match k.destr {
                Destr::Destruct => out.push(AnswerDestruct),
                Destr::Forget => out.push(AnswerForget),
                Destr::Linear => {}
            }
            let demanded = [
                (AnswerCopy, k.copy),
                (AnswerPortable, k.portable),
                (AnswerQuiet, k.quiet),
            ];
            out.extend(demanded.into_iter().filter(|&(_, d)| d).map(|(s, _)| s));
        }
        let r = self.resume;
        let excluded = [
            (ResumeWithout(ONLY_A), !r.edges.a),
            (ResumeWithout(ONLY_S), !r.edges.s),
            (ResumeNoMigrate, !r.migrates),
            (ResumeTerminates, !r.diverges),
        ];
        out.extend(excluded.into_iter().filter(|&(_, x)| x).map(|(s, _)| s));
        out
    }
}

/// What a `with` learns of its handler's clauses and `finally` (R-With): their body instance's
/// facts over Δ_inst and over the handled body, which each `with` instantiates. In them Δ_inst
/// capability `i` is level `Level::nth(i)`, uid `i` and cause index `i`; the instance's own is
/// level `Level::nth(n)` and uid `n`, `n` being Δ_inst's length; an edge to `OUTER` and a
/// `Cause::Iface` stand for the handled body's (`resume`) and the `with`'s type; regions are
/// the handler's binders by name (`SELF_REGION` an allocator's own).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct WithFacts {
    /// Per clause, its own effect, without what a body it resumes does (`None`: no such op).
    pub(super) own: Vec<Option<Eff>>,
    /// Ops whose clause may hold a borrow argument's referent across a migration, by its fact.
    pub(super) holds_args: BTreeMap<String, Fact>,
    /// Ops whose clause holds what may not move while it runs a callback argument, by its fact.
    pub(super) pins_args: BTreeMap<String, Fact>,
    /// Per op whose result or `&mut` parameters can hold a borrow: what they may borrow.
    pub(super) results: std::sync::Arc<BTreeMap<String, OpResult>>,
    /// Why `finally` may move the task before it resumes a continuation the body parked.
    pub(super) fin_moves: Fact,
    /// Δ_inst capabilities, by index, whose `Free` takes back a frame chunk the clauses or
    /// `finally` hold across a move of that frame (`InstSummary::holds_frames`), and whether
    /// that frame is a clause run nested above a driving one, with the move's fact: a `with`
    /// where it moves (and, for a nested run, whose body may make one) checks the `Free` of the
    /// capability it supplies.
    pub(super) holds_frames: BTreeMap<(usize, bool), Fact>,
    /// Δ_inst capabilities, by index, an abort through which the clauses' or `finally`'s code
    /// on its path carries across a move of the task (`InstSummary::holds_aborts`), with the
    /// move's fact: a `with` where it moves checks what an abort through the capability it
    /// supplies carries.
    pub(super) holds_aborts: BTreeMap<usize, Fact>,
    /// Δ_inst capabilities, by index, the clauses or `finally` enter beside a task
    /// (`InstSummary::beside_tasks`).
    pub(super) beside_tasks: BesideTasks,
    /// Per op whose clause may move the task on the path of an abort out of its callback
    /// argument, whose value only the perform site sees: its fact (`OpMigration::aborts_args`,
    /// R-Migrate clause 10).
    pub(super) aborts_args: BTreeMap<String, Fact>,
    /// Per op, the regions whose storage its clause writes.
    pub(super) puts: BTreeMap<String, BTreeSet<Storage>>,
    /// The clauses' joined effect, with what the bodies they resume do.
    pub(super) esc: Eff,
    /// What the values of non-tail clauses and the `abort` values of `fallible` ones, which
    /// become the `with`'s, may borrow.
    pub(super) returned: OpResult,
    /// The edges R-Edge admits at every `resume` of a clause (R-Envelope); `None`: none.
    pub(super) resumed: Option<Edges>,
    /// `finally`'s effect, the edges admitted at its `resume`s, and the regions it writes.
    pub(super) fin: Option<(Eff, Option<Edges>, BTreeSet<Storage>)>,
    /// What the clauses, and `finally`, did with the nodes each `with` names (`StateMarks`):
    /// held what the fields borrow across a migration point (or handed it to a child that may
    /// start on another thread), as a callee holds a parameter's referent; held an owner the
    /// state holds there, so it goes on using the backing its constructor argument brought on
    /// the thread the task moved to (R-Migrate, decision 714); ran the backings of the owners
    /// the state holds (each `with` enters them wherever the instance is entered, or at its
    /// exits for `finally`; R-Owner clause 9, decision 708); read what the fields borrow on
    /// another strand while the body may run (a `par` whose branches read it and resume or
    /// cancel, a cross-thread task that captures it, a device op with a field operand in
    /// flight), so each `with` keeps its body from writing that storage (R-Spawn clause 21).
    pub(super) marks: StateMarks,
    pub(super) fin_marks: StateMarks,
    /// A clause's `cancel` outside its tail position, when Δ_inst has no `Alloc`: a cancelled
    /// body whose cleanup suspends on this instance would nest a second clause frame with no
    /// capability to come from (R-FrameAlloc clause 8).
    pub(super) cancel_nests: Option<Span>,
    /// The fields `finally` reads (`self.f…`) and the capabilities it names, of Δ_inst and its
    /// own, by their names in the handler: what it captures while the body runs (`cleanup`,
    /// R-Migrate's pending cleanup).
    pub(super) fin_fields: BTreeSet<String>,
    pub(super) fin_caps: BTreeSet<String>,
    /// The `finally` block, where a `with` reports what it does that no edge site locates.
    pub(super) fin_span: Span,
}

/// The region an allocator handler introduces, as its facts name it (`WithFacts`).
pub(super) const SELF_REGION: &str = "self";

impl fmt::Display for HandlerIface {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.answer {
            Answer::Fixed(t, _) => write!(f, "answer `{t}` (fixed)")?,
            Answer::Open(k) => {
                write!(f, "answer `R`: {}", k.destr)?;
                let flags = [
                    (k.copy, " copy"),
                    (k.portable, " portable"),
                    (k.quiet, " quiet"),
                ];
                for (_, s) in flags.iter().filter(|(on, _)| *on) {
                    f.write_str(s)?;
                }
            }
        }
        write!(f, "; resume envelope {}", self.resume.edges)?;
        if self.resume.migrates {
            f.write_str(" migrates")?;
        }
        if self.resume.pinned {
            f.write_str(" pinned")?;
        }
        if !self.resume.diverges {
            f.write_str(" terminates")?;
        }
        Ok(())
    }
}

/// What the `resume` values (an op result at its perform site) and `abort` values (the `with`'s)
/// a clause or `finally` hands out may borrow.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Handed {
    /// `resume` of the clause's own continuation: its op's result.
    pub(super) own: OpResult,
    /// `resume` of a continuation taken from handler state: any suspending op's result.
    pub(super) other: OpResult,
    /// `abort(v)` in a `fallible` clause: the `with`'s value.
    pub(super) abort: OpResult,
}

/// What one clause hands out: its value, its stores through `&mut` parameters, `resume`/`abort`.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct ClauseOut {
    pub(super) result: OpResult,
    pub(super) stores: OpResult,
    pub(super) handed: Handed,
}

/// The result of checking one clause at a `with`.
pub(super) struct ClauseCheck {
    /// Its escapes: its effect as R-Conform reads it, and every A and S edge through Δ_inst
    /// its check takes.
    pub(super) eff: Eff,
    /// The edges admitted at every `resume` (R-Envelope), `None` if it never resumes.
    pub(super) resumed: Option<Edges>,
    pub(super) out: ClauseOut,
    pub(super) ty: Ty,
    /// The type of the first `abort(v)` whose value can exist: a `fallible` clause's `with` value.
    pub(super) abort_ty: Option<Ty>,
    /// The perform site's frame may be held across a migration point of the clause (R-Migrate).
    pub(super) holds_frame: Fact,
    /// The clause holds what may not move while it runs a callback argument (R-Migrate).
    pub(super) pins_args: Fact,
    /// Why its code may move the task on the path of an abort out of a callback argument
    /// (R-Migrate clause 10; empty when it does not).
    pub(super) aborts_args: Fact,
    /// What it did with the nodes the `with` names (`StateMarks`).
    pub(super) state: StateMarks,
    /// The regions whose storage the clause writes, through handles or capabilities it enters.
    pub(super) puts: BTreeSet<Storage>,
    /// The parameters it may store within, `None` the handler's fields (`InstSummary::within`).
    pub(super) within: BTreeSet<Option<usize>>,
    /// The type parameters a value the clause destroys may hold (R-TypeBound clause 9).
    pub(super) destroys: BTreeSet<String>,
    /// The regions it writes values of each type parameter into as raw storage (R-Canon
    /// clause 3).
    pub(super) stores: BTreeMap<String, BTreeSet<String>>,
    /// What its destroyers' pools hold of the handler's capabilities, per type parameter they
    /// destroy (`Ctx::destroy_pools`).
    pub(super) pools: BTreeMap<String, BTreeSet<String>>,
}

/// What a call may assume of an instance not checked yet: the top of every summary lattice
/// (R-Envelope's largest envelope, the declared bounds); rounds lower it (core.md §3.7, *Rounds*).
pub(super) fn optimistic(idx: &Index<'_>, params: &[Param], bounds: Vec<CapBound>) -> InstSummary {
    InstSummary {
        callbacks: (params.iter())
            .map(|p| match &p.ty {
                Ty::Fn(cb) => Some(CallbackSummary {
                    env: cb
                        .limit
                        .as_ref()
                        .map_or(Edges::ALL, |b| idx.resolve_bound(b).edges),
                    given: BTreeSet::new(),
                    pinned: Vec::new(),
                    holds: BTreeSet::new(),
                    handed: false,
                    handed_of: BTreeSet::new(),
                    locked: false,
                    aborts_held: Fact::new(),
                    tasks: BTreeSet::new(),
                    task_local: false,
                    cleanup_on: BTreeSet::new(),
                    in_cleanup: false,
                    quiet: BTreeSet::new(),
                    given_puts: BTreeSet::new(),
                }),
                _ => None,
            })
            .collect(),
        migrates: Fact::new(),
        aborts: BTreeMap::new(),
        pauses: BTreeMap::new(),
        holds_params: BTreeMap::new(),
        enters_backings: BTreeSet::new(),
        borrows_caps: BTreeSet::new(),
        holds_caps: BTreeSet::new(),
        kept: BTreeSet::new(),
        cleanup_on: BTreeSet::new(),
        gets: BTreeSet::new(),
        puts: BTreeSet::new(),
        sched: Fact::new(),
        holds_loans: BTreeMap::new(),
        holds_tokens: BTreeMap::new(),
        holds_frames: BTreeMap::new(),
        holds_aborts: BTreeMap::new(),
        beside_tasks: BesideTasks::new(),
        loans: Loans::default(),
        bounds,
        why: Vec::new(),
        handler: None,
        writes: BTreeMap::new(),
        moves: BTreeSet::new(),
        gains: (params.iter().enumerate())
            .map(|(i, p)| match idx.plain_through_shared(&p.ty) {
                true => (i, BTreeSet::new()),
                false => (i, (0..params.len()).filter(|&j| j != i).collect()),
            })
            .collect(),
        unstored: (0..params.len()).collect(),
        returned: BTreeSet::new(),
        within: BTreeSet::new(),
        destroys: BTreeSet::new(),
        stores: BTreeMap::new(),
        destroy_pools: BTreeMap::new(),
    }
}
