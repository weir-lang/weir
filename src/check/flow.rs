//! Flow-sensitive state: locals, scopes, ownership and origins per path.

use super::loanstate::{Repoint, Route, Spot, join_spot};
use super::*;
use factstate::{Affine, ElementRange, Term};

/// A region binder's identity: its name, made unique when the binder shadows another region or
/// a reserved name; types and diagnostics carry its rendering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RegionId(String);

impl RegionId {
    pub(super) fn named(name: &str) -> Self {
        RegionId(name.to_string())
    }
    /// A binder spelled like a region already in scope: `name#uid`.
    pub(super) fn fresh(name: &str, uid: usize) -> Self {
        RegionId(format!("{name}#{uid}"))
    }
    /// The identity as types name it.
    pub(super) fn name(&self) -> &str {
        &self.0
    }
    /// Whether a type's region slot `r` names this region.
    pub(super) fn is(&self, r: &str) -> bool {
        self.0 == r
    }
}

impl fmt::Display for RegionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// The locals whose `LocalInfo::region` names each region identity, read as `region_binder`
/// asks: the locals made since its last question are read then, and one whose region is set
/// once made goes in by `Ctx::set_region`. A local a loop pass undid may stay listed; a question
/// checks each listed local's region again.
#[derive(Default)]
pub(super) struct RegionLocals {
    read: usize,
    by: BTreeMap<String, BTreeSet<usize>>,
}

/// What a local stands for. Only `Var`s are named in source; the others are pseudo-locals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LocalKind {
    /// A `let`, a parameter, a clause parameter or a continuation binder, with the uses of its
    /// name (`None`: no code uses it).
    Var(Option<Uses>),
    /// The storage a borrow-carrying parameter's argument refers to. In a clause or `finally`,
    /// `*self`: what the handler's fields borrow.
    Referent,
    /// A non-copy field of `self`, owned by `finally` or drop glue and tracked like a local,
    /// with the uses of `self.f`. In drop glue (`glue`) the field's own glue runs after the
    /// body, so only a linear one is owed there (in `finally`, every field needing destruction
    /// is).
    SelfField { uses: Option<Uses>, glue: bool },
    /// A handler's state seen from a clause or `finally`: a borrow of it has it as an origin
    /// (R-Loan).
    SelfState,
    /// A value an enclosing expression has evaluated and not consumed yet (an earlier operand,
    /// a `with` result while `finally` runs): live and owned until its parent takes it (R-Edge,
    /// R-Migrate).
    Pending,
    /// A handler instance seen from code using its capability: owned while its `with` is
    /// active; a capability parameter is one for the whole body.
    Instance,
    /// A handler instance's state: op results that borrow it depend on it; it ends with the
    /// `with` (R-Escape, R-Loan).
    State,
    /// In a clause, the perform site's frame its borrow parameters point into: gone once
    /// `resume` or `cancel` returns, and before a `raise` clause runs.
    Frame,
    /// The earlier values of a re-initialised local: a borrow of one stays dead.
    Generation,
    /// The current variant of a storage node: a borrow into its enum payload depends on it, and
    /// a write that may change the variant replaces it with a dead `Replaced` (R-ShapeStable).
    Variant,
    /// A variant a write may have changed: a payload borrow of it stays dead.
    Replaced,
    /// Elements `lo..hi` of a raw-holding struct's storage that a call lent (a declared
    /// result origin `{v[lo..hi]}`): it depends on the storage and its shape, and stands for
    /// that part of it where R-Spawn compares what values reach (`NodeFacts::elements`).
    Element,
    /// Storage reached through a non-unique path (`Ref[r]`, `shared` handler state): no payload
    /// borrow may point into an enum a borrow of it reaches (R-ShapeStable).
    Shared,
    /// Code that runs later, until an enclosing scope ends: a spawned child that may not have
    /// started yet (until a later suspension or the end of the spawning block), or a `held`
    /// task, started where it is handed to its executor and run until that executor's `with`
    /// ends (the block binding its capability). Its captures stay borrowed (R-Escape), and
    /// unwritten if it may run on another thread (R-Spawn).
    Child,
    /// The loan one borrow expression takes of its place (R-Loan, *Exclusivity*): every value
    /// holding that borrow has it among its origins. A write that may change the place ends
    /// the loan by giving it a dead generation; no storage of its own, never dead itself.
    Loan,
    /// A `Mutex` payload made here (`mutex(…)`), its *holder*: in the origins of every value
    /// holding the mutex, and of every borrow of it, and what a store through any `&Mutex`
    /// reaching it lands in (R-Store clause 2). Its type is the mutex's; never dead itself:
    /// what it depends on is.
    Holder,
    /// The home a value inside a received one owns (an `Option`'s payload, an `Arc`'s), named by
    /// its region: it depends on the received value and, where that may be emptied, on its
    /// variant, and takes no store (R-Escape clause 15, `Checker::receive_homes`).
    Home,
    /// The borrow a parameter is, in a function whose result a type parameter types: in the
    /// origins of the parameter and of every borrow made through it, and of no value read out
    /// of what it points to (`Checker::past_borrow`), so the result says which of the two it
    /// holds (R-Store clause 19). No storage.
    Lent,
}

impl LocalKind {
    /// A pure dependency node: dead when it is not owned, whatever its type.
    pub(super) fn is_node(self) -> bool {
        matches!(
            self,
            LocalKind::Instance
                | LocalKind::State
                | LocalKind::Frame
                | LocalKind::Generation
                | LocalKind::Replaced
                | LocalKind::Element
                | LocalKind::Home
        )
    }

    /// Code that runs later, beside what follows, until an enclosing construct ends (a `held`
    /// task's record): pending past a join if pending on any path into it.
    pub(super) fn deferred(self) -> bool {
        matches!(self, LocalKind::Child)
    }

    /// Owned past a join if owned on any path into it: a deferred run (`deferred`), and an
    /// element range (R-Disjoint clause 6), which holds no value and ends only with what it
    /// depends on (the storage it views and that storage's shape), so a path that never made it
    /// does not end it: `if c { &mut v[..n] } else { &mut v[n..] }` leaves each arm's view.
    pub(super) fn joins_any(self) -> bool {
        matches!(self, LocalKind::Child | LocalKind::Element)
    }
}

#[derive(Clone)]
pub(super) struct LocalInfo {
    /// The source name: the variable, the parameter whose referent this is, the field, or what
    /// a pending value is.
    pub(super) name: String,
    pub(super) kind: LocalKind,
    /// Its type: read with `ty`, written with `set_ty` or `ty_mut`, which forget `answers`.
    ty: Ty,
    /// The type queries asked of `ty` so far (`Checker::local_answer`): a point asks them of
    /// every local live there, so they are kept here rather than looked up by type.
    answers: std::cell::Cell<TyBits>,
    pub(super) level: Level,
    pub(super) closure: Option<Rc<ClosureSig>>,
    /// The callback parameter whose code this `fn`-typed local is: the parameter itself, or the
    /// one a `let` binds it to (W-FnValue: the source is fixed where the value is bound).
    pub(super) callback: Option<String>,
    /// A captured outer local inside a closure: borrowed, never moved.
    pub(super) captured: bool,
    /// A captured owner that had handed its region to a later local where the closure is written:
    /// it names the region and binds it no more (`Ctx::is_region_binder`).
    pub(super) handed_on: bool,
    /// A region owner's region identity (R-Home). Once the local is pushed, set it only through
    /// `Ctx::set_region`, which keeps the `region_locals` index (decision 6040).
    pub(super) region: Option<RegionId>,
    /// A callback parameter of a clause whose captures R-Spawn checked at the perform site (a
    /// `held` parameter of a `cross` handler's op, or a `portable` one): it may move to another
    /// thread.
    pub(super) portable_cb: bool,
    /// A `Child` that may run on another thread (R-Spawn): a `held` task's under a `cross`
    /// handler.
    pub(super) elsewhere: bool,
    /// A `Child` held task's: the owners' backings its code runs (`Task::backs`), entered where
    /// its executor's `with` is left, which drives it (`Checker::run_finally`).
    pub(super) task_backs: VecSet<usize>,
    /// A `Pending` ghost holding the fields a reflected literal has evaluated (W-FieldLoop
    /// clause 5): the literal destroys them on an abort or exit out of a field's expression,
    /// so only a linear one is owed.
    pub(super) literal: bool,
    /// A `held` op parameter in its clause: consumed exactly once, by `task(f)`, on every path
    /// (R-Held clause 1), since its literal may own moved captures.
    pub(super) held_param: bool,
    /// `ExprInfo::exposed` survives a binding only if no path can replace the pointer.
    pub(super) exposed: bool,
    /// Where it is bound, or evaluated for a pending value; `None` for a dependency node that
    /// stands for no source binding (`LocalInfo::node`).
    pub(super) decl: Option<Span>,
    /// Where its value was last moved out, for the note of a later use (W-Move); cleared by
    /// any other consumption. A diagnostic site: no judgment reads it.
    pub(super) moved_at: std::cell::Cell<Option<Span>>,
    /// In a closure's body, whether a write on some path changed the shape this captured local
    /// borrows into, by another way than through it (`Flow::rename_but`).
    pub(super) shape_lost: std::cell::Cell<bool>,
    /// The state of a capability this code was handed (a capability parameter's, in handler
    /// code a Δ_inst instance's): its ops' declared result types that may reach an owner that
    /// state holds and lend it to this code, out of its view (`Checker::op_results`); `None`:
    /// none.
    pub(super) lent: Option<Rc<[Ty]>>,
    /// It stands for all it reaches, though typed as one position (what a `resume` value
    /// borrows, `Ctx::answer`): no stand-in lies below it, so its type says nothing of what a
    /// borrow of it may be (`Ctx::stood_ty`). A mark of the node, which a closure's copy keeps.
    pub(super) whole: bool,
}

/// A local's type query answers (`LocalInfo::answers`): `Checker::type_answer`'s bits, asked
/// under the type parameters of `stamp`; `0`, which no list has, before any.
#[derive(Clone, Copy, Default)]
pub(super) struct TyBits {
    stamp: u64,
    bits: u32,
}

impl LocalInfo {
    pub(super) fn new(
        name: impl Into<String>,
        kind: LocalKind,
        ty: Ty,
        level: Level,
        decl: Span,
    ) -> Self {
        LocalInfo {
            decl: Some(decl),
            ty,
            ..LocalInfo::node(name, kind, level)
        }
    }
    /// Its type.
    pub(super) fn ty(&self) -> &Ty {
        &self.ty
    }
    /// Gives it type `ty`, forgetting what was asked of the old one.
    pub(super) fn set_ty(&mut self, ty: Ty) {
        self.ty = ty;
        self.answers.take();
    }
    /// Its type to change in place, forgetting what was asked of it.
    pub(super) fn ty_mut(&mut self) -> &mut Ty {
        self.answers.take();
        &mut self.ty
    }
    /// This local with type `ty`, nothing asked of it yet.
    pub(super) fn with_ty(mut self, ty: Ty) -> Self {
        self.set_ty(ty);
        self
    }
    /// The answer to the type query of bits `bits` (`TyQuery::bits`) under the type parameters
    /// of `stamp`: the one kept, else `ask`'s of its type, kept.
    pub(super) fn answer(
        &self,
        stamp: u64,
        bits: (u32, u32),
        ask: impl FnOnce(&Ty) -> bool,
    ) -> bool {
        if let Some(answer) = self.kept_answer(stamp, bits) {
            return answer;
        }
        let answer = ask(&self.ty);
        self.keep_answer(stamp, bits, answer);
        answer
    }
    /// The type of the storage node it stands for, where one type says it: a local's or a
    /// field's (a parameter's referent is typed by the borrow pointing at it, not its own).
    pub(super) fn storage_ty(&self) -> Option<&Ty> {
        match (self.kind, &self.ty) {
            (LocalKind::Var(_) | LocalKind::SelfField { .. } | LocalKind::Holder, s) => Some(s),
            _ => None,
        }
    }
    /// The answer kept for the query of bits `(known, value)` (`TyQuery::bits`) under the type
    /// parameters of `stamp`, if one is.
    fn kept_answer(&self, stamp: u64, (known, value): (u32, u32)) -> Option<bool> {
        let k = self.answers.get();
        (k.stamp == stamp && k.bits & known != 0).then_some(k.bits & value != 0)
    }
    /// Keeps `answer` for the query of bits `(known, value)` under the type parameters of
    /// `stamp`, forgetting those kept under others.
    fn keep_answer(&self, stamp: u64, (known, value): (u32, u32), answer: bool) {
        let mut k = self.answers.get();
        if k.stamp != stamp {
            k = TyBits { stamp, bits: 0 };
        }
        k.bits |= known | if answer { value } else { 0 };
        self.answers.set(k);
    }
    /// A dependency node: no type of its own, bound nowhere in the source.
    pub(super) fn node(name: impl Into<String>, kind: LocalKind, level: Level) -> Self {
        LocalInfo {
            name: name.into(),
            kind,
            ty: Ty::Unit,
            level,
            closure: None,
            callback: None,
            captured: false,
            handed_on: false,
            region: None,
            portable_cb: false,
            elsewhere: false,
            task_backs: VecSet::new(),
            literal: false,
            held_param: false,
            exposed: false,
            decl: None,
            lent: None,
            whole: false,
            moved_at: std::cell::Cell::new(None),
            shape_lost: std::cell::Cell::new(false),
            answers: std::cell::Cell::default(),
        }
    }
    /// What this capability state lends out of view (`lent`), empty for any other node.
    pub(super) fn lent(&self) -> &[Ty] {
        self.lent.as_deref().unwrap_or(&[])
    }
    /// Whether this is a closure body's copy of storage of the enclosing code, which a write
    /// through the handles it holds writes there: a captured local, or a stand-in for what one
    /// received (`receive`: a parameter's referent and those below it, `*self`'s).
    pub(super) fn captured_storage(&self) -> bool {
        self.captured
            && matches!(
                self.kind,
                LocalKind::Var(_) | LocalKind::Referent | LocalKind::Home
            )
    }
    /// How diagnostics name the local.
    pub(super) fn label(&self) -> String {
        match self.kind {
            LocalKind::Var(_)
            | LocalKind::Instance
            | LocalKind::Generation
            | LocalKind::Variant
            | LocalKind::Replaced
            | LocalKind::Element
            | LocalKind::Loan => self.name.clone(),
            LocalKind::Shared => "non-unique storage".to_string(),
            LocalKind::Holder => format!("the payload of `{}`", self.name),
            LocalKind::Home => format!("the home in `{}`", self.name),
            LocalKind::Lent => format!("the borrow `{}`", self.name),
            LocalKind::Pending | LocalKind::Child => format!("<{}>", self.name),
            LocalKind::Referent => format!("*{}", self.name),
            LocalKind::SelfField { .. } => format!("self.{}", self.name),
            LocalKind::SelfState => "self".to_string(),
            LocalKind::State => format!("{}.state", self.name),
            LocalKind::Frame => format!("{}(..)", self.name),
        }
    }
    /// Why a use fails once this storage is gone (R-Escape).
    pub(super) fn lost(&self) -> String {
        match self.kind {
            LocalKind::Instance => format!(
                "the handler instance `{}`, whose `with` has ended",
                self.name
            ),
            LocalKind::State => format!(
                "the state of handler instance `{}`, whose `with` has ended",
                self.name
            ),
            LocalKind::Frame => format!(
                "the frame of the perform site of `{}`, which is gone once the body is resumed, cancelled or unwound, or handed to the device or another worker with its continuation",
                self.name
            ),
            LocalKind::Generation => format!(
                "an earlier value of `{}`, which has been moved or destroyed",
                self.name
            ),
            LocalKind::Replaced => format!(
                "the shape of `{}` it was borrowed from (its variant or its elements), which a write may have changed",
                self.name
            ),
            _ => format!("`{}`, which has been moved or destroyed", self.label()),
        }
    }
}

#[derive(Clone)]
pub(super) enum Binding {
    Local(usize),
    Cap(Box<CapInfo>),
    /// A closure's `for<r: region>` binder and its identity: it names a region, not a value.
    Region(String),
}

/// Whose `Cont`, `Queue` or `Slots` value this is (R-ContCapture, owners): fresh and empty,
/// carrying this clause's or `finally`'s own handler state, or foreign (crossed a boundary or a
/// borrow).
/// `OwnCont` is the clause's own continuation, the `cont k` binder itself: only a `resume` or
/// `slot_submit` that names it directly may borrow its frame or park it. A value read of it is
/// an ordinary `Own` (`expr.rs`), so a copy is not the own continuation. A join keeps `OwnCont`
/// only where every path holds the binder.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Owner {
    Fresh,
    OwnCont,
    Own,
    #[default]
    Foreign,
}

impl Owner {
    pub(super) fn join(self, o: Owner) -> Owner {
        match (self, o) {
            (Owner::Fresh, x) | (x, Owner::Fresh) => x,
            (Owner::OwnCont, Owner::OwnCont) => Owner::OwnCont,
            (Owner::Own | Owner::OwnCont, Owner::Own | Owner::OwnCont) => Owner::Own,
            _ => Owner::Foreign,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Flow {
    pub(super) owned: Vec<bool>,
    /// Locals owned on some path into here but not on every one (a join of owned and moved):
    /// unowned for every use (`get`), but where one is released on the paths that still own it,
    /// that release may run (`may_own`, R-Owner clause 5). Disjoint from `owned`; `set` clears.
    pub(super) maybe: BTreeSet<usize>,
    /// Origins per local: the locals whose storage a borrow held by it points into (R-Escape).
    pub(super) origins: Origins,
    pub(super) dead: bool,
    /// Where each `(holder, origin)` pair first arose on this path (R-Escape's primary location).
    pub(super) stores: BTreeMap<(usize, usize), Span>,
    /// The (holder, origin) pairs a call on this path gave storage of a type parameter's type
    /// through a trait op's handed-out `Mutex` payload whose borrow that parameter's `owned`
    /// does not close (`write_back_owned`, R-HandOut clause 7): a missing `owned` did not cause
    /// the holder to hold them (decision 15525). Joined by union; an assignment resetting the
    /// holder's origins drops its pairs (`record_stores`).
    pub(super) elided_gains: BTreeSet<(usize, usize)>,
    /// Per `with` of this function, by level: the state its aborts reach it in, after the
    /// guards and `with` exits they cross have run. Shared with the paths forked from this one
    /// until a path records an abort, as are `unwinding` and `exits`: a join takes a map both
    /// paths still share as it is.
    pub(super) aborted: Shared<BTreeMap<Level, Flow>>,
    /// Abort paths on their way out, by the level of the innermost `with` of this function
    /// they cross, where they stopped: that `with`'s exit runs on each next, at its end,
    /// then the rest of its unwind (`Checker::unwind_on`). One per abort point, target and
    /// trial, joined over the paths into that point.
    pub(super) unwinding: Shared<BTreeMap<Level, BTreeMap<UnwindKey, Unwinding>>>,
    /// What the A edges of an abort path leaving the code unit depend on (R-Bound).
    pub(super) abort_why: Fact,
    /// By uid, the capabilities a migration point on this path left behind (R-Migrate).
    pub(super) stale: BTreeMap<usize, Stale>,
    /// Per local holding continuations, its owner; a local not here is foreign (R-ContCapture).
    pub(super) owners: BTreeMap<usize, Owner>,
    /// Per exit target (by level; `OUTER` for `return`), the joined flow state and values of
    /// structured exits targeting it.
    pub(super) exits: Shared<Exits>,
    /// What decision 15's fragment knows of this path's integer locals (R-OverflowFact).
    pub(super) facts: factstate::Facts,
    /// Storage not yet initialised on this path (a `let … = uninit` local, an `&out`
    /// parameter's referent), with the fields set so far (R-Init).
    pub(super) uninit: BTreeMap<usize, BTreeSet<String>>,
    /// How each loan whose place no path names was reached from a local not written since
    /// (`Checker::route`), and the value a pattern moved into a local, from what it took apart.
    pub(super) routes: BTreeMap<usize, Route>,
}

/// Which abort an unwinding path is: its target, the point it leaves through, and whether it
/// is a trial (`Unwinding::trial`).
pub(super) type UnwindKey = (Level, Option<ExprId>, bool);

/// Per exit target (by level; `OUTER` for `return`), the joined flow state and values of
/// structured exits targeting it (`Flow::exits`).
pub(super) type Exits = BTreeMap<(Level, bool), (Flow, ExitVals)>;

/// The values of the structured exits to one target, a set in the order they were recorded.
/// Each value is shared with the paths forked from the path that recorded it: a copy costs a
/// count per value, and two paths' sets begin with the same values, which a join skips by
/// identity.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ExitVals(Vec<Rc<ExitVal>>);

impl ExitVals {
    pub(super) fn one(v: ExitVal) -> ExitVals {
        ExitVals(vec![Rc::new(v)])
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &ExitVal> {
        self.0.iter().map(|v| &**v)
    }

    pub(super) fn first(&self) -> Option<&ExitVal> {
        self.0.first().map(|v| &**v)
    }

    /// Each value, to change through `Rc::make_mut` where it does change: one left alone stays
    /// shared.
    pub(super) fn values_mut(&mut self) -> impl Iterator<Item = &mut Rc<ExitVal>> {
        self.0.iter_mut()
    }

    /// Adds the values of `other` this set lacks, in their order (decision 581). The values
    /// both sets took from the path they forked from lead both, the same values: those are
    /// skipped before any is compared.
    pub(super) fn join(&mut self, other: ExitVals) {
        let shared = (self.0.iter().zip(&other.0))
            .take_while(|(a, b)| Rc::ptr_eq(a, b))
            .count();
        for v in other.0.into_iter().skip(shared) {
            if !self.0.contains(&v) {
                self.0.push(v);
            }
        }
    }
}

impl IntoIterator for ExitVals {
    type Item = ExitVal;
    type IntoIter = std::iter::Map<std::vec::IntoIter<Rc<ExitVal>>, fn(Rc<ExitVal>) -> ExitVal>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter().map(Rc::unwrap_or_clone)
    }
}

impl<'a> IntoIterator for &'a ExitVals {
    type Item = &'a ExitVal;
    type IntoIter = std::iter::Map<std::slice::Iter<'a, Rc<ExitVal>>, fn(&Rc<ExitVal>) -> &ExitVal>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|v| &**v)
    }
}

/// An abort path stopped at a `with` it crosses (`Flow::unwinding`): its state after the
/// guards and `with` exits inside that `with` ran, with what the rest of its unwind needs.
#[derive(Clone)]
pub(super) struct Unwinding {
    /// Where the abort was taken, for the diagnostics of the guards it runs.
    pub(super) span: Span,
    /// What its A edge depends on (R-Bound), for a path that leaves the code unit.
    pub(super) why: Fact,
    /// A trial's abort (`Checker::callback_edges`): when the rest of its unwind fails, the
    /// abort is not admitted after all and these lose A.
    pub(super) trial: Option<TrialAbort>,
    /// The abort, as the diagnostics of the guards it runs name it.
    pub(super) what: String,
    /// The storage uninitialised where the abort was taken (R-Init): what the guards it
    /// crosses initialise of it ends with the scopes the abort ends.
    pub(super) uninit: BTreeSet<usize>,
    /// What the abort carries to its target, held while the code on its path runs.
    pub(super) carried: InFlight,
    pub(super) state: Flow,
}

/// What an abort carries to its target while the code on its path runs, its guards, the
/// `finally` of each `with` it crosses and the destruction of an operand its op owns (R-Edge
/// clause 2): each value it brings, with its type, what it borrows and where the abort was taken
/// (a `fallible` clause's `abort` value, a `raise` op's arguments); where only the target's
/// `with` knows the value (a `fallible` clause's, reached through a capability this code was
/// given), the abort's fact; and the callback parameters whose closure's abort it is, whose
/// value only the code supplying the closure sees.
#[derive(Clone, Debug, Default)]
pub(super) struct InFlight {
    pub(super) values: Vec<(Ty, BTreeSet<usize>, Span)>,
    pub(super) unknown: Fact,
    pub(super) callbacks: BTreeSet<String>,
}

impl InFlight {
    /// Adds value `v`, once.
    pub(super) fn add(&mut self, v: (Ty, BTreeSet<usize>, Span)) {
        if !self.values.contains(&v) {
            self.values.push(v);
        }
    }
    /// What either of two joined paths of one abort carries.
    pub(super) fn join(&mut self, o: InFlight) {
        for v in o.values {
            self.add(v);
        }
        self.unknown.union(o.unknown);
        self.callbacks.extend(o.callbacks);
    }
}

/// Who loses A when a trial's abort fails past the `with` it stopped at.
#[derive(Clone)]
pub(super) enum TrialAbort {
    /// The callback parameters a call called (`bound_calls`).
    Calls(VecSet<String>),
    /// The resumed bodies of this clause or `finally` (`Ctx::resumed`).
    Resumed,
}

/// One `return` or `break` value leaving to a target. The derived `==` compares fields in
/// order: the exit's spans and node first, which tell two exits apart without comparing their
/// types (`ExitVals::join` compares each new exit with every earlier one of its target).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ExitVal {
    pub(super) span: Span,
    pub(super) val_span: Span,
    /// The exit expression, the point its value is dropped at by a target that drops it.
    pub(super) at: Option<ExprId>,
    pub(super) ty: Ty,
    pub(super) origins: BTreeSet<usize>,
    pub(super) owner: Owner,
    pub(super) value_gets: BTreeSet<String>,
    /// The shallowest scope depth the exit has ended so far: the scopes from it inward. It
    /// ends the rest as it crosses each `with` (`Checker::close_exit_scopes`).
    pub(super) closed: usize,
}

/// What the branches of an enclosing `par` share (R-Par clauses 4–5): every node a write,
/// move or capture is compared with, wherever the code making it is checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Par {
    /// Code of the `par` body, or a closure body run there: the locals before `first`, and
    /// `body`, the `body_scope` of the clause or `finally` the `par` is written in, the code a
    /// `return` there would leave the branch for; how each local the body names from outside
    /// reaches what it does, in every branch.
    Branch {
        first: usize,
        body: usize,
        named: Rc<super::gates::Gates>,
    },
    /// A closure body checked at its literal in a branch, which runs wherever the closure goes:
    /// its copies of the nodes the branches share.
    Captured(Rc<BTreeSet<usize>>),
}

impl Par {
    /// Whether node `id` is storage every branch shares.
    pub(super) fn shares(&self, id: usize) -> bool {
        match self {
            Par::Branch { first, .. } => id < *first,
            Par::Captured(shared) => shared.contains(&id),
        }
    }
}

/// What runs beside the code being checked, other than the cross-thread children in its scope,
/// which are its locals (R-Spawn clause 14): the sibling branches of an enclosing `par`, which
/// share what `par` says (R-Par clause 5), and the enclosing `with`s whose instance reads what
/// its fields borrow on another strand while the body runs (R-Spawn clause 21), as the instance
/// node and where it reads, innermost last, with whether only a branch of a `par` does
/// (`Marks::branched`). Every write is compared with it by one routine
/// (`Checker::write_beside`), and a closure literal's body is judged in it, wherever the closure
/// then runs (`Captures::beside`).
#[derive(Clone, Debug, Default)]
pub(super) struct Beside {
    pub(super) par: Option<Par>,
    pub(super) withs: Vec<(usize, Span, bool)>,
}

impl Beside {
    /// Whether node `id` is storage the branches of an enclosing `par` share.
    pub(super) fn shares(&self, id: usize) -> bool {
        self.par.as_ref().is_some_and(|p| p.shares(id))
    }
}

/// An enclosing `loop` target in the current body.
#[derive(Clone, Debug)]
pub(super) struct LoopTarget {
    pub(super) label: Option<String>,
    pub(super) level: Level,
    pub(super) scope_depth: usize,
    pub(super) par: Option<Par>,
    pub(super) expected: Option<Ty>,
}

/// Where a loop's run is in this code unit: per loop whose fixpoint encloses it, outermost
/// first, and then for itself, its body and how many loops with that body the enclosing pass
/// entered before it (`Checker::loop_site`). Each pass of an enclosing loop reaches the loops
/// in its body at the same sites.
pub(super) type LoopSite = Vec<(BlockId, usize)>;

/// A loop whose fixpoint is being computed (`check_loop`).
pub(super) struct LoopFrame {
    pub(super) site: LoopSite,
    /// Per loop body, how many loops with it the current pass has entered.
    pub(super) entered: HashMap<BlockId, usize>,
}

/// What a loop's head iterates to its fixpoint (decision 59): the origins of the locals
/// declared before it, the owners, the stale tokens, the facts and what is initialised, and the
/// loans of the loan nodes declared before it, which a pass is not undone of (decision 688).
/// `of` names every field of `Flow`, so a component added there must say whether the head
/// carries it.
#[derive(Clone)]
pub(super) struct HeadState {
    origins: Vec<BTreeSet<usize>>,
    owners: BTreeMap<usize, Owner>,
    stale: BTreeMap<usize, Stale>,
    facts: factstate::Facts,
    uninit: BTreeMap<usize, BTreeSet<String>>,
    loans: BTreeMap<usize, super::loanstate::Loan>,
    loan_ends: BTreeMap<usize, super::loanstate::LoanEnded>,
}

impl HeadState {
    /// The head state of `flow` and `ctx` over the first `n0` locals.
    pub(super) fn of(ctx: &Ctx, flow: &Flow, n0: usize) -> HeadState {
        let Flow {
            origins,
            owners,
            stale,
            facts,
            uninit,
            // Ownership is the entry's at every head (decision 59), which the run's entry
            // state, compared by `LoopRun::locals`' kinds and types, does not tell: a warm
            // start keeps the new entry's.
            owned: _,
            maybe: _,
            dead: _,
            // Diagnostic sites and causes, and the paths a run leaves by: no part of a head.
            stores: _,
            elided_gains: _,
            aborted: _,
            unwinding: _,
            exits: _,
            abort_why: _,
            // Only ever dropped on the way to the fixpoint (`head_join`), from the entry's.
            routes: _,
        } = flow;
        HeadState {
            origins: (0..n0).map(|id| origins.get(id).clone()).collect(),
            owners: owners.clone(),
            stale: stale.clone(),
            facts: facts.clone(),
            uninit: uninit.range(..n0).map(|(&id, s)| (id, s.clone())).collect(),
            loans: Self::loans(ctx, n0),
            loan_ends: ctx
                .nodes
                .loan_ends
                .range(..n0)
                .map(|(&l, e)| (l, e.clone()))
                .collect(),
        }
    }
    /// The loans of the loan nodes below `n0`, as a pass's undo cuts them (`Loan::cut`): the part of a loop's head that lives in `ctx`, which a pass
    /// may grow but never undoes, so the loop is stable only once a pass leaves it as it was.
    pub(super) fn loans(ctx: &Ctx, n0: usize) -> BTreeMap<usize, super::loanstate::Loan> {
        (ctx.nodes.loans.range(..n0))
            .map(|(&l, loan)| (l, loan.clone().cut(n0)))
            .collect()
    }
    /// Whether every path in this state is in `o`'s too: each local holds no more origins, each
    /// owner and stale token joins into `o`'s, `o`'s facts all hold here, the same storage is
    /// initialised, and each loan is one of `o`'s, of no more storage.
    pub(super) fn below(&self, o: &HeadState) -> bool {
        let owner = |id| self.owners.get(id).copied().unwrap_or_default();
        self.origins.len() == o.origins.len()
            && (self.origins.iter().zip(&o.origins)).all(|(a, b)| a.is_subset(b))
            && (o.owners.iter()).all(|(id, &w)| owner(id).join(w) == w)
            && !join_stale(&mut o.stale.clone(), &self.stale)
            && factstate::Facts::widen(&o.facts, &self.facts) == o.facts
            && self.uninit == o.uninit
            && (self.loans.iter()).all(|(l, a)| {
                (o.loans.get(l)).is_some_and(|b| {
                    a.base.is_subset(&b.base)
                        && a.behind.is_subset(&b.behind)
                        && a.via.is_subset(&b.via)
                        && super::loanstate::path_covers(&b.path, &a.path)
                })
            })
    }
    /// Joins this state into the head `head` of a loop over `n0` locals, and its loans into
    /// `ctx`, for a run of the loop entered in a state at or above the one this run was: the
    /// run's fixpoint is at or below the new one, so iterating from the join reaches the same
    /// fixpoint as iterating from the entry state. The head's origins name the loans its run
    /// took, which a code unit checked again (a closure body, in each pass of a loop around
    /// it) has not taken yet. Stale tokens of capabilities the new run is not inside
    /// (`outer_caps`) are left out. Returns whether the head changed.
    pub(super) fn warm(
        &self,
        ctx: &mut Ctx,
        head: &mut Flow,
        n0: usize,
        outer_caps: &BTreeSet<usize>,
    ) -> bool {
        let mut changed = false;
        if (0..n0).any(|id| !self.origins[id].is_subset(head.origins(id))) {
            let joined = (0..n0)
                .map(|id| head.origins(id).union(&self.origins[id]).copied().collect())
                .collect();
            head.origins.reset(&ctx.locals, joined);
            changed = true;
        }
        let owners: BTreeMap<usize, Owner> = (head.owners.iter())
            .map(|(&id, &o)| {
                (
                    id,
                    o.join(self.owners.get(&id).copied().unwrap_or_default()),
                )
            })
            .filter(|&(_, o)| o != Owner::Foreign)
            .collect();
        if owners != head.owners {
            head.owners = owners;
            changed = true;
        }
        let stale = (self.stale.iter())
            .filter(|(uid, _)| outer_caps.contains(uid))
            .map(|(&uid, s)| (uid, s.clone()))
            .collect();
        changed |= join_stale(&mut head.stale, &stale);
        let facts = factstate::Facts::widen(&head.facts, &self.facts);
        if facts != head.facts {
            head.facts = facts;
            changed = true;
        }
        for (&l, a) in &self.loans {
            match ctx.nodes.loans.get_mut(&l) {
                Some(b) => {
                    if !a.base.is_subset(&b.base)
                        || !a.behind.is_subset(&b.behind)
                        || !a.via.is_subset(&b.via)
                    {
                        b.base.extend(a.base.iter().copied());
                        b.behind.extend(a.behind.iter().copied());
                        b.via.extend(a.via.iter().copied());
                        changed = true;
                    }
                    changed |= super::loanstate::join_into(&mut b.path, &a.path);
                    for (&way, s) in &a.may {
                        changed |= join_spot(&mut b.may, way, s.clone());
                    }
                }
                None => {
                    ctx.nodes.loans.insert(l, a.clone());
                    changed = true;
                }
            }
        }
        for (&l, end) in &self.loan_ends {
            ctx.nodes.loan_ends.entry(l).or_insert_with(|| end.clone());
        }
        changed
    }
}

/// A loop's last run at its site (`LoopSite`): the locals declared before it, the state it
/// was entered in, and the fixpoint its head reached.
pub(super) struct LoopRun {
    pub(super) locals: Vec<(String, LocalKind, Ty)>,
    pub(super) entry: HeadState,
    pub(super) head: HeadState,
}

/// A non-portable token in scope at a migration point that R-Migrate did not find held there:
/// a later use (a lexical resolution, or a name shadowed at the point, or out of view of a
/// closure body run there) is on the thread the task moved to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Stale {
    /// The migration point and what it does, as R-Migrate reports it.
    pub(super) at: Span,
    pub(super) doing: String,
    /// The capability, as diagnostics name it.
    pub(super) name: String,
    /// Why it may not move there (`Checker::token_unportable`): its signature, or what its
    /// handler's fields borrow.
    pub(super) unportable: String,
    /// The callback parameters whose call is the migration point (it migrates only if one does);
    /// empty for an unconditional point.
    pub(super) calls: VecSet<String>,
    /// Why the point migrates and why the token is not portable (R-Bound).
    pub(super) why: (Fact, Fact),
}

/// Joins `from` into `into`: stale unconditionally if any path left a token behind so (the first
/// point found is reported), else after any callback the paths called. Returns whether it grew.
pub(super) fn join_stale(into: &mut BTreeMap<usize, Stale>, from: &BTreeMap<usize, Stale>) -> bool {
    let mut grew = false;
    for (&uid, s) in from {
        match into.get_mut(&uid) {
            None => {
                into.insert(uid, s.clone());
                grew = true;
            }
            Some(t) if t.calls.is_empty() => {}
            Some(t) if s.calls.is_empty() => {
                *t = s.clone();
                grew = true;
            }
            Some(t) => {
                for g in &s.calls {
                    grew |= t.calls.insert(g.clone());
                }
            }
        }
    }
    grew
}

pub(super) static NO_ORIGINS: BTreeSet<usize> = BTreeSet::new();

/// Origins per local, each set shared with the paths forked from this one until a path
/// changes it (an absent set is empty). Keyed sparsely: a scan of every holder costs what
/// the holders hold, not every local the unit ever made. Beside them, the holders of each node
/// that may be a loan (`may_loan`), kept by every write here, so the loans a write may end are
/// found without a walk of every holder's set (`held_loans`).
#[derive(Clone, Default)]
pub(super) struct Origins {
    sets: BTreeMap<usize, Rc<BTreeSet<usize>>>,
    loans: BTreeMap<usize, BTreeSet<usize>>,
}

/// Whether node `x` may be a loan: a loan node, or one `locals` has not made yet (a loop's
/// head names the nodes its passes made, which the next pass makes again).
fn may_loan(locals: &[LocalInfo], x: usize) -> bool {
    locals.get(x).is_none_or(|l| l.kind == LocalKind::Loan)
}

impl Origins {
    pub(super) fn get(&self, id: usize) -> &BTreeSet<usize> {
        self.sets.get(&id).map_or(&NO_ORIGINS, |s| s)
    }
    /// Holder `h` holds node `x` (just added to its set).
    fn index(&mut self, locals: &[LocalInfo], h: usize, x: usize) {
        if may_loan(locals, x) {
            self.loans.entry(x).or_default().insert(h);
        }
    }
    /// Holder `h` no longer holds node `x`.
    fn unindex(loans: &mut BTreeMap<usize, BTreeSet<usize>>, h: usize, x: usize) {
        if let Some(hs) = loans.get_mut(&x)
            && hs.remove(&h)
            && hs.is_empty()
        {
            loans.remove(&x);
        }
    }
    pub(super) fn add(
        &mut self,
        locals: &[LocalInfo],
        id: usize,
        xs: impl IntoIterator<Item = usize>,
    ) {
        let s = self.sets.entry(id).or_default();
        let mut added = Vec::new();
        for x in xs {
            if !s.contains(&x) {
                Rc::make_mut(s).insert(x);
                added.push(x);
            }
        }
        for x in added {
            self.index(locals, id, x);
        }
    }
    fn set(&mut self, locals: &[LocalInfo], id: usize, s: BTreeSet<usize>) {
        if let Some(old) = self.sets.get(&id) {
            for &x in old.iter() {
                Self::unindex(&mut self.loans, id, x);
            }
        }
        for &x in &s {
            self.index(locals, id, x);
        }
        if s.is_empty() {
            self.sets.remove(&id);
        } else {
            self.sets.insert(id, Rc::new(s));
        }
    }
    /// The nodes that may be loans (`held_loans`), each with its holders, that `o` does not say
    /// the same holders of.
    pub(super) fn loans_apart<'a>(
        &'a self,
        o: &'a Origins,
    ) -> impl Iterator<Item = (usize, &'a BTreeSet<usize>)> {
        (self.loans.iter())
            .filter(|&(l, hs)| o.loans.get(l) != Some(hs))
            .map(|(&l, hs)| (l, hs))
    }
    /// Each local holds what it holds in either `self` or `o`.
    pub(super) fn join(&mut self, o: &Origins) {
        let Origins { sets, loans } = self;
        for (&id, os) in &o.sets {
            // A node `o` indexes may be a loan; one it does not is none.
            let mut index = |x: usize| {
                if o.loans.contains_key(&x) {
                    loans.entry(x).or_default().insert(id);
                }
            };
            match sets.get_mut(&id) {
                None => {
                    sets.insert(id, os.clone());
                    os.iter().for_each(|&x| index(x));
                }
                Some(s) if !Rc::ptr_eq(s, os) && !os.is_subset(s) => {
                    let s = Rc::make_mut(s);
                    for &x in os.iter() {
                        if s.insert(x) {
                            index(x);
                        }
                    }
                }
                Some(_) => {}
            }
        }
    }
    /// The origins of the first `n` locals as `sets` gives them, and none past them.
    pub(super) fn reset(&mut self, locals: &[LocalInfo], sets: Vec<BTreeSet<usize>>) {
        *self = Origins::default();
        for (id, s) in sets.into_iter().enumerate() {
            self.set(locals, id, s);
        }
    }
    /// Every node some local's origins name that may be a loan, in order (a superset of the
    /// loans held).
    pub(super) fn held_loans(&self) -> impl Iterator<Item = usize> + '_ {
        self.loans.keys().copied()
    }
    /// The locals whose origins name loan `l`.
    pub(super) fn holders_of(&self, l: usize) -> impl Iterator<Item = usize> + '_ {
        self.loans.get(&l).into_iter().flatten().copied()
    }
    /// Whether `l` is a loan that nothing holds here.
    pub(super) fn is_unheld(&self, l: usize) -> bool {
        self.holders_of(l).next().is_none()
    }
    /// Every holder of node `from` but those in `keep` holds the nodes `to` instead.
    fn rename<'a>(
        &mut self,
        locals: &[LocalInfo],
        from: usize,
        to: impl IntoIterator<Item = &'a usize> + Copy,
        keep: &[usize],
    ) {
        let Origins { sets, loans } = self;
        for (&h, o) in sets.iter_mut() {
            if o.contains(&from) && !keep.contains(&h) {
                let o = Rc::make_mut(o);
                o.remove(&from);
                Self::unindex(loans, h, from);
                for &x in to {
                    if o.insert(x) && may_loan(locals, x) {
                        loans.entry(x).or_default().insert(h);
                    }
                }
            }
        }
    }
}

impl Flow {
    pub(super) fn get(&self, id: usize) -> bool {
        self.owned.get(id).copied().unwrap_or(false)
    }
    pub(super) fn set(&mut self, id: usize, v: bool) {
        if self.owned.len() <= id {
            self.owned.resize(id + 1, false);
        }
        self.owned[id] = v;
        self.maybe.remove(&id);
    }
    /// Whether some path into here still owns local `id`: owned, or owned on only some of the
    /// paths that joined (`maybe`).
    pub(super) fn may_own(&self, id: usize) -> bool {
        self.get(id) || self.maybe.contains(&id)
    }
    /// Local `id` is gone; whether it was owned, and on only some paths, for `take_back`.
    pub(super) fn give_up(&mut self, id: usize) -> (bool, bool) {
        let was = (self.get(id), self.maybe.contains(&id));
        self.set(id, false);
        was
    }
    /// Local `id` is owned as `give_up` found it.
    pub(super) fn take_back(&mut self, id: usize, (owned, maybe): (bool, bool)) {
        self.set(id, owned);
        if maybe {
            self.maybe.insert(id);
        }
    }
    pub(super) fn origins(&self, id: usize) -> &BTreeSet<usize> {
        self.origins.get(id)
    }
    /// `origins` and every node they reach through current origins.
    pub(super) fn reach(&self, origins: &BTreeSet<usize>) -> BTreeSet<usize> {
        self.reach_but(origins, &NO_NODES)
    }
    /// `reach`, but for the nodes `past` and what is reached through them alone.
    pub(super) fn reach_but(
        &self,
        origins: &BTreeSet<usize>,
        past: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut work: Vec<usize> = origins.iter().copied().collect();
        while let Some(o) = work.pop() {
            if !past.contains(&o) && seen.insert(o) {
                work.extend(self.origins(o).iter().copied());
            }
        }
        seen
    }
    pub(super) fn owner(&self, id: usize) -> Owner {
        self.owners.get(&id).copied().unwrap_or_default()
    }
    pub(super) fn set_owner(&mut self, id: usize, o: Owner) {
        match o {
            Owner::Foreign => self.owners.remove(&id),
            o => self.owners.insert(id, o),
        };
    }
    /// Local `id` also holds `xs` (`locals`: the unit's, which tell the loans among them).
    pub(super) fn add_origins(
        &mut self,
        locals: &[LocalInfo],
        id: usize,
        xs: impl IntoIterator<Item = usize>,
    ) {
        self.origins.add(locals, id, xs);
    }
    pub(super) fn set_origins(
        &mut self,
        locals: &[LocalInfo],
        id: usize,
        origins: BTreeSet<usize>,
    ) {
        self.origins.set(locals, id, origins);
    }
    /// This path's state for a path leaving it (an exit or an abort), which records no exits or
    /// aborts of its own. Facts are not carried (an abort path's guards may write what they
    /// name), but which terms may change behind the path's back is.
    pub(super) fn fork(&self) -> Flow {
        let Flow {
            owned,
            maybe,
            origins,
            dead: _,
            stores,
            elided_gains,
            aborted: _,
            unwinding: _,
            abort_why: _,
            stale,
            owners,
            exits: _,
            facts,
            uninit,
            routes,
        } = self;
        Flow {
            owned: owned.clone(),
            maybe: maybe.clone(),
            origins: origins.clone(),
            stores: stores.clone(),
            elided_gains: elided_gains.clone(),
            stale: stale.clone(),
            owners: owners.clone(),
            uninit: uninit.clone(),
            facts: facts.unstable_only(),
            routes: routes.clone(),
            ..Flow::default()
        }
    }
    /// Whether loan `l` was reached from the value `r` starts at, not written since, by a route
    /// that parts from it.
    pub(super) fn parted(&self, l: usize, r: Option<&Route>) -> bool {
        r.is_some_and(|r| self.routes.get(&l).is_some_and(|o| o.parts(r)))
    }
    /// Every holder of node `from` holds `to` instead (a new generation of `from`'s storage),
    /// except the holders in `keep`.
    pub(super) fn rename_but(
        &mut self,
        locals: &[LocalInfo],
        from: usize,
        to: usize,
        keep: &[usize],
    ) {
        if locals[from].kind == LocalKind::Variant {
            for (h, l) in locals.iter().enumerate() {
                if l.captured && !keep.contains(&h) && self.origins(h).contains(&from) {
                    l.shape_lost.set(true);
                }
            }
        }
        self.origins.rename(locals, from, &[to], keep);
    }
    /// Every holder of node `from` but those in `keep` holds the nodes `to` instead, and each
    /// store record of `from` names them: what a call lent its body (`with_lock`'s payload) is
    /// the lender's storage once the body has run.
    pub(super) fn rename_into(
        &mut self,
        locals: &[LocalInfo],
        from: usize,
        to: &BTreeSet<usize>,
        keep: &[usize],
    ) {
        self.origins.rename(locals, from, to, keep);
        self.routes.remove(&from);
        let moved: Vec<((usize, usize), Span)> = (self.stores.iter())
            .filter(|((h, o), _)| *o == from && !keep.contains(h))
            .map(|(&k, &s)| (k, s))
            .collect();
        for ((h, o), s) in moved {
            self.stores.remove(&(h, o));
            for &t in to {
                self.stores.entry((h, t)).or_insert(s);
            }
        }
        let given: Vec<usize> = (self.elided_gains.iter())
            .filter(|&&(h, o)| o == from && !keep.contains(&h))
            .map(|&(h, _)| h)
            .collect();
        for h in given {
            self.elided_gains.remove(&(h, from));
            self.elided_gains.extend(to.iter().map(|&t| (h, t)));
        }
    }
    /// Records `span` as where `holder` gained each of `origins`; a whole-value store
    /// (`replace`) supersedes earlier sites.
    pub(super) fn record_stores(
        &mut self,
        holder: usize,
        origins: &BTreeSet<usize>,
        span: Span,
        replace: bool,
    ) {
        if replace {
            // Only `holder`'s entries, a range of the map: a scan of every store per store made
            // N stores cost N².
            let mine: Vec<(usize, usize)> = (self.stores.range((holder, 0)..=(holder, usize::MAX)))
                .map(|(&k, _)| k)
                .collect();
            for k in mine {
                self.stores.remove(&k);
            }
            let given: Vec<(usize, usize)> = (self.elided_gains)
                .range((holder, 0)..=(holder, usize::MAX))
                .copied()
                .collect();
            for k in given {
                self.elided_gains.remove(&k);
            }
        }
        for &o in origins {
            self.stores.entry((holder, o)).or_insert(span);
        }
    }
    /// Where `holder` came to borrow `origin`, directly or through what it borrows.
    pub(super) fn store_site(&self, holder: usize, origin: usize) -> Option<Span> {
        let mut seen = BTreeSet::from([holder]);
        let mut work = vec![holder];
        while let Some(h) = work.pop() {
            if let Some(&s) = self.stores.get(&(h, origin)) {
                return Some(s);
            }
            work.extend(self.origins(h).iter().filter(|&&o| seen.insert(o)));
        }
        None
    }
}

#[derive(Clone)]
pub(super) struct ClauseCtx {
    pub(super) recv: Recv,
    /// Capabilities with a lower level are outer (Δ_inst).
    pub(super) base: Level,
    pub(super) kind: Kind,
    pub(super) with_ty: Ty,
    pub(super) fields: Rc<[Param]>,
    /// An `Alloc`/`Free` clause: any suspension is R-AllocNoSuspend, so R-Loan stays silent.
    pub(super) allocator: bool,
    /// The clause's `held` op parameters, which only `task(f)` may take (R-Held), each with the
    /// clause's name of its group parameter where it is `held(g)`, which only `task_in(g, f)`
    /// may take (clause 11).
    pub(super) held: Vec<(String, Option<String>)>,
    /// What each callback parameter's closure is held to at the perform site: the limit its
    /// op's declaration writes (R-Envelope clause 12), under the clause's name for it.
    pub(super) limits: Rc<[(String, Bound)]>,
    /// In an `Alloc` `resize` clause: its block parameter, which borrows the storage of the
    /// caller's live allocation, so outside `unsafe` only a `resize` perform may take it
    /// (R-UnsafeScope clause 3).
    pub(super) lent: Option<String>,
    pub(super) cross: bool,
    /// `finally` (not a clause): where the slot and shutdown built-ins run.
    pub(super) finally: bool,
    /// The handler is `strict`: a `par` branch may resume or cancel (R-Par).
    pub(super) strict: bool,
    /// Why this handler may not run `par` (R-Par, R-SharedState); empty when it may.
    pub(super) par_denied: Rc<[(Reason, Fact)]>,
    /// Why another thread may not read the handler's state while this code runs (R-Spawn,
    /// R-SharedState); empty when it may.
    pub(super) unshared: Rc<[Reason]>,
    /// In a clause: the op's return type and a map from parameter name to its origin node.
    pub(super) op_ret: Option<Ty>,
    pub(super) clause_param_refs: BTreeMap<String, usize>,
    /// In a clause whose unlent result may hand out what its one borrow-carrying parameter's
    /// referent holds (R-HandOut clause 7, `Checker::holds_shared_only`): that referent, a value
    /// read through which holds what it holds, not the referent (`read_origins`).
    pub(super) contents_read: Option<usize>,
    /// In a clause of an allocator with a region of its own: that region (`SELF_REGION`), whose
    /// storage `bytes_storage` makes (research/alloc-storage.md §2.3).
    pub(super) own_storage: Option<String>,
    /// The `bytes_storage` operands of the handler that name bytes living as long as the
    /// instance, which it holds a loan of for its life (`storage_operands`, R-UnsafeScope
    /// clause 10).
    pub(super) storage_operands: Rc<BTreeSet<ExprId>>,
    /// In a clause of a canonical handler whose trait's row names no `Panic`: that trait, which
    /// fixes the clause's row, so R-OverflowFact offers no `Panic` to trap with.
    pub(super) fixed_row: Option<String>,
    /// In a clause of a handler whose clauses resume or cancel outside their tail position
    /// (R-FrameAlloc clauses 6, 8): the uid of the Δ_inst `Alloc` their frame chunks come
    /// from, whose `free` a drive in the clause's tail position runs (clause 7).
    pub(super) frame_cap: Option<usize>,
}

impl ClauseCtx {
    /// This clause's context as a closure body inside it sees it, which names each node `o`
    /// as `f(o)` (its copy of the clause's), dropping a parameter referent it does not see:
    /// a node id means something only in the context that numbered it (decision 6863). It
    /// names every field, so a field added here must say whether it names a node.
    pub(super) fn remap(&self, f: &dyn Fn(usize) -> Option<usize>) -> ClauseCtx {
        let ClauseCtx {
            recv,
            base,
            kind,
            with_ty,
            fields,
            allocator,
            held,
            limits,
            lent,
            cross,
            finally,
            strict,
            par_denied,
            unshared,
            op_ret,
            clause_param_refs,
            contents_read,
            own_storage,
            storage_operands,
            fixed_row,
            frame_cap,
        } = self;
        ClauseCtx {
            recv: *recv,
            base: *base,
            kind: *kind,
            with_ty: with_ty.clone(),
            fields: Rc::clone(fields),
            allocator: *allocator,
            held: held.clone(),
            limits: Rc::clone(limits),
            lent: lent.clone(),
            cross: *cross,
            finally: *finally,
            strict: *strict,
            par_denied: Rc::clone(par_denied),
            unshared: Rc::clone(unshared),
            op_ret: op_ret.clone(),
            clause_param_refs: (clause_param_refs.iter())
                .filter_map(|(p, &r)| Some((p.clone(), f(r)?)))
                .collect(),
            contents_read: contents_read.and_then(f),
            own_storage: own_storage.clone(),
            storage_operands: Rc::clone(storage_operands),
            fixed_row: fixed_row.clone(),
            // A capability uid, which every context names alike.
            frame_cap: *frame_cap,
        }
    }
}

/// Why a rule fails, computed before the site that reports it: the message's clause and the
/// places it points at, as notes (messages name no positions).
#[derive(Clone, Debug)]
pub(super) struct Reason {
    pub(super) msg: String,
    pub(super) notes: Vec<Note>,
}

impl Reason {
    pub(super) fn bare(msg: String) -> Reason {
        Reason {
            msg,
            notes: Vec::new(),
        }
    }
}

/// How a call takes one argument expression (`Ctx::call_args`).
#[derive(Clone, Copy, Default)]
pub(super) struct ArgUse {
    /// An `&mut` or borrow local whose writes the call records with the callee's footprint
    /// rather than as a whole borrow (R-Footprint).
    pub(super) footed: bool,
    /// An `&mut` the call cannot keep: facts about its place die at the call, not for good.
    pub(super) transient: bool,
    /// An `&mut x` an `&out` parameter initialises (R-Init).
    pub(super) out: bool,
    /// An `&mut p` operand of a call or built-in whose later operands are still being checked
    /// (`Ctx::reserve_operands`).
    pub(super) reserved: bool,
    /// A method's receiver (the callee's first parameter is `self`), as reports name it.
    pub(super) receiver: bool,
    /// An argument the callee writes through nowhere but may hand back (`hands_back`), as
    /// reports name it.
    pub(super) handed_back: bool,
}

/// A closure body run where it is called by name (`Ctx::layers`): the scopes from `from` on
/// are its own; below them a name resolves only if its literal could name it (`names`), and
/// first to `aliases`, the literal's bindings that the code here names otherwise, innermost
/// last.
pub(super) struct NameLayer {
    pub(super) from: usize,
    pub(super) aliases: Scope,
    pub(super) names: Rc<HashSet<String>>,
}

/// One lexical scope's bindings in the order they were made, with each name's bindings chained
/// from the last, so a name resolves in a scope without scanning it (`Ctx::lookup`). The chain
/// runs by the name's hash: `find` compares names along it.
#[derive(Default)]
pub(super) struct Scope {
    items: Vec<(String, Binding)>,
    /// Per name hash, the position of the last binding here with it.
    last: crate::fxhash::FxMap<u64, u32>,
    /// Per position, the previous binding here with the same name hash.
    prev: Vec<Option<u32>>,
    /// The positions of the capability bindings, ascending (`Ctx::caps`).
    caps: Vec<u32>,
}

fn name_key(name: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = crate::fxhash::FxHasher::default();
    name.hash(&mut h);
    h.finish()
}

/// A name looked up through scopes, with its hash (`name_key`), taken once for every scope.
#[derive(Clone, Copy)]
struct NameKey<'a>(u64, &'a str);

impl<'a> NameKey<'a> {
    fn of(name: &'a str) -> Self {
        NameKey(name_key(name), name)
    }
}

impl Scope {
    pub(super) fn push(&mut self, (n, b): (String, Binding)) {
        let at = u32::try_from(self.items.len()).expect("scope size");
        self.prev.push(self.last.insert(name_key(&n), at));
        if matches!(b, Binding::Cap(_)) {
            self.caps.push(at);
        }
        self.items.push((n, b));
    }

    /// Drops the bindings from position `len` on.
    pub(super) fn truncate(&mut self, len: usize) {
        while self.caps.last().is_some_and(|&c| c as usize >= len) {
            self.caps.pop();
        }
        while self.items.len() > len {
            let (n, _) = self.items.pop().expect("a binding");
            match self.prev.pop().expect("its chain") {
                Some(p) => self.last.insert(name_key(&n), p),
                None => self.last.remove(&name_key(&n)),
            };
        }
    }

    /// The capability bindings here, in order.
    fn caps(&self) -> impl DoubleEndedIterator<Item = (&str, &CapInfo)> {
        (self.caps.iter()).filter_map(|&i| match &self.items[i as usize] {
            (n, Binding::Cap(c)) => Some((n.as_str(), &**c)),
            _ => None,
        })
    }

    /// The value of the binding at position `i`; its name and kind stay.
    pub(super) fn binding_mut(&mut self, i: usize) -> Option<&mut Binding> {
        self.items.get_mut(i).map(|(_, b)| b)
    }

    /// Each binding's value, in order; the names and kinds stay.
    pub(super) fn bindings_mut(&mut self) -> impl Iterator<Item = &mut Binding> {
        self.items.iter_mut().map(|(_, b)| b)
    }

    /// What `f` gives the last binding here of `name` it gives something.
    fn find_map<'s, T>(
        &'s self,
        name: NameKey<'_>,
        f: &mut impl FnMut(&'s Binding) -> Option<T>,
    ) -> Option<T> {
        let NameKey(key, name) = name;
        let mut at = self.last.get(&key).copied();
        while let Some(i) = at {
            let (n, b) = &self.items[i as usize];
            if n == name
                && let Some(x) = f(b)
            {
                return Some(x);
            }
            at = self.prev[i as usize];
        }
        None
    }
}

impl std::ops::Deref for Scope {
    type Target = [(String, Binding)];
    fn deref(&self) -> &Self::Target {
        &self.items
    }
}

impl<'a> IntoIterator for &'a Scope {
    type Item = &'a (String, Binding);
    type IntoIter = std::slice::Iter<'a, (String, Binding)>;
    fn into_iter(self) -> Self::IntoIter {
        self.items.iter()
    }
}

impl From<Vec<(String, Binding)>> for Scope {
    fn from(items: Vec<(String, Binding)>) -> Self {
        items.into_iter().collect()
    }
}

impl FromIterator<(String, Binding)> for Scope {
    fn from_iter<I: IntoIterator<Item = (String, Binding)>>(it: I) -> Self {
        let mut s = Scope::default();
        it.into_iter().for_each(|nb| s.push(nb));
        s
    }
}

#[derive(Default)]
pub(super) struct Ctx {
    pub(super) scopes: Vec<Scope>,
    /// Closure bodies run where they are called (innermost last): below each layer's first
    /// scope, a name resolves as at the literal, so only through the layer's own bindings.
    pub(super) layers: Vec<NameLayer>,
    pub(super) locals: Vec<LocalInfo>,
    pub(super) level: Level,
    pub(super) guards: Vec<GuardFrame>,
    /// The `with_lock`s whose callbacks' bodies enclose the current point, innermost last.
    pub(super) locks: Vec<Rc<LockRun>>,
    /// Levels of the `with` blocks of this function enclosing the current point.
    pub(super) withs: Vec<Level>,
    /// Per enclosing `with` of this code unit whose clauses fix its answer type, innermost
    /// last: its level, that type and, where a clause's value may borrow what the fields
    /// borrow, its instance node. A `fallible` clause's `abort` value is the `with`'s: what an
    /// abort to it carries.
    pub(super) answers: Vec<(Level, Ty, Option<usize>)>,
    /// Ranges of the code enclosing expressions and blocks evaluate after this point.
    pub(super) live: Vec<LiveRange>,
    /// Pending values, innermost last: in scope for every point until their parent takes them.
    pub(super) pending: Vec<usize>,
    /// The level where the innermost enclosing `shield` was entered.
    pub(super) shield: Option<Level>,
    /// How many `unsafe { … }` blocks enclose the current point (R-UnsafeScope).
    pub(super) unsafe_depth: usize,
    /// Activated regions (`with r { … }`).
    pub(super) active: Vec<String>,
    pub(super) clause: Option<Rc<ClauseCtx>>,
    /// The type of `self` in drop glue.
    pub(super) self_ty: Option<Ty>,
    /// Inferred envelopes of callback parameters (R-Envelope).
    pub(super) callbacks: BTreeMap<String, Edges>,
    /// What this code holds across its calls of each callback parameter (R-Migrate).
    pub(super) pins: BTreeMap<String, Pin>,
    /// The type `resume` returns outside a clause (a `finally` block).
    pub(super) resume_ty: Option<Ty>,
    /// What a resumed continuation does through this frame: the `with` body's edges to outer
    /// handlers and its clauses' (R-Edge, R-Migrate at `resume`); S edges take the receiver
    /// loan along (R-Loan).
    pub(super) resume_eff: Eff,
    /// In `finally`: the uid of the handler's own instance, which its own capability, `resume`
    /// and `cancel` enter and whose clauses read and write `self` (R-Loan clause 6).
    pub(super) own_cap: Option<usize>,
    /// The body of a clause or `finally` (not a closure in it), which owns the handler's state
    /// and so its continuations (R-ContCapture, owners).
    pub(super) resume_site: bool,
    /// The edges R-Edge admits at every `resume` so far, intersected (R-Envelope).
    pub(super) resumed: Option<Edges>,
    /// In `finally` and drop glue, which own `self`: the pseudo-local of each non-copy field.
    pub(super) self_fields: Option<SelfFields>,
    /// In a clause, `finally`, or a closure inside one: the `SelfState` pseudo-local.
    pub(super) self_state: Option<usize>,
    /// In a clause, `finally`, drop glue, or a closure inside one: the `*self` referent, which
    /// a value read out of `self` depends on.
    pub(super) self_deps: Option<usize>,
    /// The stand-ins below `*self` (`Checker::receive_self`): what the borrows its fields hold
    /// point to, at every depth, storage that outlives this code as `*self` does.
    pub(super) self_stands: std::ops::Range<usize>,
    /// In a clause, `finally`, or a closure inside one, by field position: the stand-in for
    /// the backings an owner the field may hold brought (`None` for a field that holds none),
    /// which a value read or borrowed out of the field depends on besides `*self`. Handler code
    /// sees its fields as a callee sees its parameters, so these are the referents of owner
    /// parameters: marked, they are the handler's `StateMarks::owners` (R-Owner clause 8).
    pub(super) self_backs: Vec<Option<usize>>,
    /// In a clause or `finally`: the `State` node of each Δ_inst instance, which only tells
    /// apart whose state a loan borrows (R-Loan).
    pub(super) inst_states: BTreeSet<usize>,
    /// In a clause or `finally`: the `Instance` node of each Δ_inst instance, which depends on
    /// `*self` and outlives this code as it does; what uses the instance depends on it.
    pub(super) inst_nodes: BTreeSet<usize>,
    /// In a clause, `finally`, or a closure inside one: the `Instance` node of each Δ_inst
    /// instance, apart from all that code received (R-Loan clause 27): it reaches and writes
    /// none of it (`held_writes`, *Handing*), though it depends on `*self`.
    pub(super) delta_nodes: BTreeSet<usize>,
    /// In a function, `finally` and drop glue: the nodes beside `*self` and the Δ_inst
    /// instances that outlive this code (a function's or drop glue's capability parameters,
    /// `finally`'s own capability's instance), which the storage outliving it may come to borrow
    /// (`left_behind`).
    pub(super) outer_nodes: BTreeSet<usize>,
    /// In a clause: the perform site's frame, which its borrow parameters point into.
    pub(super) frame: Option<usize>,
    /// In a clause or `finally`: what a `resume`'s value, the answer (the `with` body's value
    /// or another clause's), borrows, typed by the answer type. It lies outside the `with`,
    /// where nothing this code knows of need outlive it (R-HandOut clause 2, R-Store clause 6).
    pub(super) answer: Option<usize>,
    /// The facts keyed by or naming dependency nodes.
    pub(super) nodes: NodeFacts,
    /// The integer field paths facts name (`Term::Field`), numbered as they are first read.
    pub(super) fields: std::cell::RefCell<super::factstate::FieldTerms>,
    /// How the calls being checked take their argument expressions, while they check them.
    pub(super) call_args: BTreeMap<ExprId, ArgUse>,
    /// The `&mut p` operands of the built-ins being checked whose result borrows nothing of
    /// them (`Spec::lends`): `p` may lie in storage a handle reaches (W-Type clause 15).
    pub(super) builtin_operands: BTreeSet<ExprId>,
    /// In a function body: what its arguments referred to at entry, storage that outlives the
    /// call.
    pub(super) referents: BTreeSet<usize>,
    /// In a function body: the index of each capability parameter, by uid.
    pub(super) cap_index: BTreeMap<usize, usize>,
    /// The function's capability parameters, by uid, in its body and in every closure literal's
    /// written there (whose `cap_index` is empty): an executor among them is one a caller
    /// supplies, which the closure a task's callback is supplied with may name (R-Held clause 8).
    pub(super) unit_caps: Rc<BTreeSet<usize>>,
    /// Each capability in view that is no parameter of the code unit, by uid: where its handler
    /// is installed (R-Envelope clause 13).
    pub(super) seats: BTreeMap<usize, Seat>,
    /// The types of the ghost terms facts name (`Term::Ghost`): an element range's bounds as
    /// they were when the call lent it, a parameter's values at entry.
    pub(super) ghosts: Vec<Ty>,
    /// In a private function declaring no entry facts: the terms that hold a parameter's value
    /// at entry throughout, by path, so a fact its body needs of them is a `requires` its
    /// author may write (`Checker::entry_requires`).
    pub(super) entry_terms: Option<Box<super::facts::EntryTerms>>,
    /// In a function body declaring `ensures`: what each return must establish (R-EnsureFact).
    pub(super) ensures: super::factstate::Ensured,
    /// What declared result facts say of each call's subjects (the result, a payload of one
    /// variant), by call expression, fresh at each evaluation of the call (R-EnsureFact
    /// clause 3); by `match` expression, the payload a `match` returning its one payload
    /// binder stands for, as its result (clause 5).
    pub(super) subjects: BTreeMap<ExprId, Rc<[super::factstate::Subject]>>,
    /// The subjects of the call a `let` bound each local to, which a `match` of the local
    /// binds while their terms still equal their ghosts (`Checker::subject_of`).
    pub(super) subject_lets: BTreeMap<usize, Rc<[super::factstate::Subject]>>,
    /// What each field of a struct literal held once it was made, by the expression of its first
    /// field, fresh at each evaluation; and of the local a `let` bound one to (`tie_parts`).
    pub(super) literals: BTreeMap<ExprId, Rc<[super::factstate::Part]>>,
    pub(super) literal_lets: BTreeMap<usize, Rc<[super::factstate::Part]>>,
    /// The type parameters of this unit a value it destroys may hold (R-TypeBound): a
    /// function's undeclared `drops` bound is checked at a call only for these.
    pub(super) destroyed_tparams: BTreeSet<String>,
    /// The type parameters of this unit with undeclared `drops` bounds a value it writes into
    /// raw storage may hold, with the regions of that storage (R-TypeBound clause 9).
    pub(super) stored_tparams: BTreeMap<String, BTreeSet<String>>,
    /// The type parameters of this unit with undeclared `drops` bounds that code with a pool of
    /// its own destroys (a callee or handler through its `drops` bound, drop glue with its
    /// capabilities, a canonical handler resolved here), each with the capability
    /// parameters of this unit every such pool holds (`Checker::note_pool`), which R-Canon
    /// clause 11 meets a canonical handler's trait row with. Shared, as `fields` is: a pool is
    /// checked where only `&Ctx` is in hand.
    pub(super) destroy_pools: RefCell<BTreeMap<String, BTreeSet<String>>>,
    /// What the glue of each type argument a callee or handler destroys with its pool does over
    /// that pool (`check_targ_drops`), with the type argument's span: its loans and R-NoReentry
    /// pairs, which the call or `with` instantiating it takes back and meets (`pool_glue_met`).
    /// Shared, as `destroy_pools` is.
    pub(super) pool_glue: RefCell<Vec<(Ty, GlueUse, Span)>>,
    /// A closure's captures of uninitialised storage, which only the enclosing code initialises.
    pub(super) uninit_captures: BTreeSet<usize>,
    /// In a closure literal's body: how many stores into storage outside it the body makes,
    /// which leave it a borrow only where it runs (W-ClosureBorrow clause 6).
    pub(super) closure_stores: Option<std::cell::Cell<usize>>,
    /// In a function body: its `&mut` parameters and the fields it may write through each
    /// (R-Footprint).
    pub(super) param_foots: Vec<ParamFoot>,
    /// The initialiser of the `let` being checked, a place or a borrow of one: an `&mut` it
    /// names writes nothing until the name is used (R-Footprint clause 2).
    pub(super) named: Option<ExprId>,
    /// In a function body: each integer parameter the body never writes (no assignment, no
    /// `&mut` of it), so it holds its entry value throughout, by local, with its position and
    /// name; a raw write at such an index is one slot (R-Footprint clause 7).
    pub(super) fixed_params: BTreeMap<usize, (usize, std::sync::Arc<str>)>,
    /// In `finally`: the fields of `self` that the handler's clauses read, which a resumed or
    /// cancelled continuation may reach.
    pub(super) reentry: BTreeSet<String>,
    /// In a closure: the storage of the enclosing code it writes, directly or through a held
    /// closure (R-Spawn).
    pub(super) cap_writes: BTreeSet<CapWrite>,
    /// In a closure literal's body: the tasks it hands over through a capability it captures
    /// (`Checker::hold_task` in its captured scope), in its own nodes; the enclosing code holds
    /// them from the literal on (R-Held clause 6).
    pub(super) held_out: Option<Vec<Task>>,
    /// The referents of closure literals' own parameters, here or in the code around this one,
    /// each with the level its literal binds its own capability parameters at: what the caller
    /// hands one may be made over any capability bound up to there (`Ctx::judges`).
    pub(super) handed: BTreeMap<usize, Level>,
    /// Regions whose storage this code unit writes (through a `Ref`/`Gen`, a pool or arena
    /// built-in, a callee, or a closure it builds): a `fn` body's summary exports them.
    pub(super) region_writes: BTreeSet<Storage>,
    /// This code writes raw storage no node stands for (R-Footprint clause 7): a closure's
    /// raw writes are the enclosing code's (`note_raw_write`).
    pub(super) raw_writes: bool,
    /// The first `unsafe` block of this code or a closure it builds, which may make a borrow no
    /// origin follows (`ptr_ref`): what a caller may assume it stores is its signature's.
    pub(super) unsafe_code: Option<Span>,
    /// The first store of such a borrow in one of them.
    pub(super) unsafe_store: Option<Span>,
    /// What the borrows with no origins that code before here made point at (`ptr_ref` of a
    /// `static`): storage that has some may hold one, so what is read through a borrow of such a
    /// type may be read through it.
    pub(super) unfollowed: Vec<Ty>,
    /// The locals naming each region identity, for `region_binder` (`RegionLocals`).
    pub(super) region_locals: RefCell<RegionLocals>,
    /// In a `fn` body: its block and the `&mut` parameters whose stores the exit check reports
    /// instead of the block's scope-end check (R-Store).
    pub(super) out_params: Option<(BlockId, BTreeSet<usize>)>,
    /// In a `fn` body or clause: the referents of its `&mut` parameters and every stand-in below
    /// them (`leave_unit`'s `own`), each with its parameter: storage outliving the unit,
    /// which every scope end inside it judges as a holder (R-Store clause 6, decision 3664).
    pub(super) out_referents: BTreeMap<usize, usize>,
    /// While `unwind_on` runs the guards an abort crosses: whether the abort lands at a `with`
    /// of this unit, past which its path goes on here. One that leaves the unit is judged at its
    /// exit (`leave_unit`), so a guard's scope ends on it leave the referents to that.
    pub(super) guard_lands: bool,
    /// `(holder, origin)` pairs a block end has reported (R-Escape, R-Store): the exit check
    /// skips them.
    pub(super) escaped: BTreeSet<(usize, usize)>,
    /// The `finally` blocks of the enclosing `with`s of this code unit, innermost last: each
    /// runs on whatever thread the task has moved to (R-Migrate).
    pub(super) cleanups: Vec<Cleanup>,
    /// What runs beside this code: an enclosing `par`'s branches, the enclosing `with`s whose
    /// instance reads beside the body (R-Par, R-Spawn clause 21).
    pub(super) beside: Beside,
    /// Enclosing `loop` targets in the current body, innermost last.
    pub(super) loops: Vec<LoopTarget>,
    /// Each block, `match` arm or counted `for` binder scope's `(scope_depth, end, end_span)`,
    /// parallel to those scopes in `scopes`: a block's and a binder's `Point::End`, an arm's
    /// `Point::ArmEnd` (`leave_block`). An exit judges only the scopes it ends that are here.
    pub(super) block_ends: Vec<(usize, Point, Span)>,
    /// The `scope_depth` of each `with` block's own scope enclosing this point,
    /// innermost last: a structured exit ends the scopes inside the innermost one it crosses
    /// where it leaves, and the rest as it crosses each (`Checker::close_exit_scopes`).
    pub(super) with_scopes: Vec<usize>,
    /// Depth of the innermost `on_abort` guard block (`scope_depth` at entry).
    pub(super) guard_scope: Option<usize>,
    /// Expected return type of the current body (`None` in `par` branch).
    pub(super) ret_ty: Option<Ty>,
    /// `scope_depth` of the current body's outermost scope.
    pub(super) body_scope: usize,
    /// Whether `locals` may hold a child (`LocalKind::Child`): set where one is made or a
    /// closure body captures from code that made one, so `child_written_use` and
    /// `live_children` scan the scope for them only then.
    pub(super) has_children: bool,
}

/// Meets `into`'s destroyers' pools per type parameter with `more`'s (`Ctx::destroy_pools`): a
/// parameter keeps the capability parameters every pool holds.
pub(super) fn meet_pools(
    into: &mut BTreeMap<String, BTreeSet<String>>,
    more: BTreeMap<String, BTreeSet<String>>,
) {
    for (tp, held) in more {
        match into.entry(tp) {
            std::collections::btree_map::Entry::Occupied(mut e) => {
                e.get_mut().retain(|c| held.contains(c));
            }
            std::collections::btree_map::Entry::Vacant(e) => {
                e.insert(held);
            }
        }
    }
}

/// The facts of a `Ctx` keyed by or naming dependency nodes: a loop pass drops its own
/// (`retain_below`), a closure body sees them through its captures (`captured`).
#[derive(Default)]
pub(super) struct NodeFacts {
    /// The `Generation` node of each re-initialisable local, once it has one.
    pub(super) gens: BTreeMap<usize, usize>,
    /// Per storage node a payload borrow points into, its `Variant` node (R-ShapeStable).
    pub(super) variants: BTreeMap<usize, usize>,
    /// The function's own names for the nodes an `inside` bound component may name: its
    /// capability parameters' instances and states, its borrow parameters' referents; in a
    /// closure body, the captured copies of them (R-Bound, R-Held clause 10).
    pub(super) inside_names: BTreeMap<usize, Inside>,
    /// The `Element` nodes made so far: the storage nodes each is part of and its index range.
    pub(super) elements: BTreeMap<usize, super::factstate::ElementRange>,
    /// The `Loan` node of each borrow expression, by-borrow payload binder and call result
    /// checked so far (R-Loan, *Exclusivity*).
    pub(super) loan_sites: BTreeMap<super::loanstate::LoanAt, usize>,
    /// Per `Loan` node, the place it lends.
    pub(super) loans: BTreeMap<usize, super::loanstate::Loan>,
    /// Per ended `Loan` node, what last ended it, where, and the re-point it met it at if only
    /// there, for the diagnostic.
    pub(super) loan_ends: BTreeMap<usize, super::loanstate::LoanEnded>,
    /// The dead generation of each `Loan` node that has one, with its loan.
    pub(super) loan_gens: BTreeMap<usize, usize>,
    /// `&out` parameters and the referent each must initialise (R-Init).
    pub(super) out_refs: BTreeMap<usize, usize>,
    /// The `Shared` node, once a borrow through a non-unique path made one (R-ShapeStable).
    pub(super) shared: Option<usize>,
    /// What the code checked so far did with each node, whatever the path (`Marks`): held
    /// across a migration point, its backing run, read on another strand beside a `with` body.
    /// Summaries project it onto the nodes their users name; a closure's maps into its
    /// enclosing code's. `point_check` records into it through a shared context.
    pub(super) marks: RefCell<BTreeMap<usize, Marks>>,
    /// The stand-in instances, by uid, for the backings of owners this code was handed, which it
    /// cannot see (R-Unseen clause 1): what each owner's value reaches here, and the points that
    /// met it where they used the owner (`Checker::stand_in`). Carried in `Eff::backs` and
    /// `CapInfo::backs` as any backing is, so wherever code that uses the owner runs (a closure,
    /// a started child, an instance holding the owner or its region capability), the entry
    /// meets it (R-Loan).
    pub(super) unseen: RefCell<StandIns>,
    /// Per dead generation of a variant node, the holders an assignment retired into it that
    /// would have been retired with every type parameter closed (`retire_variants_by`): a
    /// missing `owned` did not cause their loss (decision 12610).
    pub(super) retired_anyway: BTreeSet<(usize, usize)>,
    /// Per variant node, the call whose result a tie took on it only because another type
    /// parameter's `canon` bound lends out of a value of a parameter's type (R-ShapeStable
    /// clause 12), with the note a loss of that shape gives (`Checker::check_fn_call`).
    pub(super) lent_ties: BTreeMap<usize, (Span, String)>,
    /// Per `Loan` node of an operand that storage may hold after the call, the callee and its
    /// parameter, as a message names them (`Checker::kept_operands`).
    pub(super) kept_by: BTreeMap<usize, String>,
}

impl NodeFacts {
    /// Drops the facts of the nodes from `n0` on, which a loop pass declared (`undo_pass`).
    pub(super) fn retain_below(&mut self, n0: usize) {
        let NodeFacts {
            gens,
            variants,
            elements,
            loan_sites,
            loans,
            loan_ends,
            loan_gens,
            shared,
            marks,
            lent_ties,
            kept_by,
            // Set at the unit's entry, below every pass's nodes.
            inside_names: _,
            out_refs: _,
            // By uid: the passes name the same stand-in (`stand_in`), readers skip dropped nodes.
            unseen: _,
            // Only ever withholds a cause: a pass makes its nodes again in the same order, so an
            // entry an undone pass left names what the next one retires (or hands out) again, or
            // withholds one.
            retired_anyway: _,
        } = self;
        gens.retain(|_, &mut g| g < n0);
        loan_gens.retain(|&g, _| g < n0);
        variants.retain(|_, &mut v| v < n0);
        loan_sites.retain(|_, &mut l| l < n0);
        *loans = (std::mem::take(loans).into_iter())
            .filter(|&(l, _)| l < n0)
            .map(|(l, loan)| (l, loan.cut(n0)))
            .collect();
        loan_ends.retain(|&l, _| l < n0);
        elements.retain(|&e, _| e < n0);
        *shared = shared.filter(|&s| s < n0);
        marks.get_mut().retain(|&x, _| x < n0);
        lent_ties.retain(|&v, _| v < n0);
        kept_by.retain(|&l, _| l < n0);
    }

    /// Records a call's tie `note` (`lent_ties`) on each variant node of `shape`.
    pub(super) fn note_lent_tie(&mut self, shape: &BTreeSet<usize>, note: &Option<(Span, String)>) {
        if let Some(n) = note {
            for &v in shape {
                self.lent_ties.insert(v, n.clone());
            }
        }
    }

    /// The facts a closure body starts from, its captures' renamed by `to_inner`. Element
    /// ranges and stand-ins see only the first `seen` captures, not the ended loans taken after
    /// them for their generations.
    pub(super) fn captured(&self, to_inner: &BTreeMap<usize, usize>, seen: usize) -> NodeFacts {
        let NodeFacts {
            gens: _,
            variants,
            inside_names,
            elements,
            loan_sites: _,
            loans,
            loan_ends,
            loan_gens,
            out_refs,
            shared,
            marks: _,
            retired_anyway: _,
            unseen,
            lent_ties,
            kept_by,
        } = self;
        fn rekey<T: Clone>(
            m: &BTreeMap<usize, T>,
            get: impl Fn(&usize) -> Option<usize>,
        ) -> BTreeMap<usize, T> {
            m.iter()
                .filter_map(|(k, v)| Some((get(k)?, v.clone())))
                .collect()
        }
        let get = |o: &usize| to_inner.get(o).copied();
        let early = |o: &usize| get(o).filter(|&n| n < seen);
        let both = |m: &BTreeMap<usize, usize>| -> BTreeMap<usize, usize> {
            m.iter()
                .filter_map(|(a, b)| Some((get(a)?, get(b)?)))
                .collect()
        };
        let set = |s: &BTreeSet<usize>| s.iter().filter_map(get).collect();
        NodeFacts {
            // The body's own: its re-initialisations, borrow sites and marks (mapped out after it).
            gens: BTreeMap::new(),
            loan_sites: BTreeMap::new(),
            marks: RefCell::default(),
            retired_anyway: BTreeSet::new(),
            // A tie made outside is noted at a loss inside of the shape it took.
            lent_ties: rekey(lent_ties, get),
            kept_by: rekey(kept_by, get),
            // A write inside retires the payload borrows taken outside (R-ShapeStable).
            variants: both(variants),
            // The enclosing function's names for what its `inside` bounds may name (R-Bound).
            inside_names: rekey(inside_names, get),
            // Element ranges keep their storage and bounds inside (R-Disjoint), with what the
            // facts here say of the bounds: ghost terms are fixed, so it holds wherever it runs.
            elements: (elements.iter())
                .filter_map(|(e, r)| {
                    let lost = super::factstate::ElementRange::LOST;
                    let r = super::factstate::ElementRange {
                        starts: (r.starts.iter()).map(|l| get(l).unwrap_or(lost)).collect(),
                        site: None,
                        of: r.of.iter().filter_map(early).collect(),
                        within: r.within.clone(),
                        at: (r.at.iter())
                            .map(|s| Spot {
                                base: s.base.iter().filter_map(early).collect(),
                                path: s.path.clone(),
                            })
                            .collect(),
                        ..*r
                    };
                    Some((early(e)?, r))
                })
                .collect(),
            // Loans keep their places inside (R-Loan): a write in the body ends the captured ones.
            loans: (loans.iter())
                .filter_map(|(l, loan)| {
                    // One a capture may still hold keeps its place where nothing here holds the
                    // loan itself.
                    let (loan, repoint) = match loan.repoint {
                        Some(Repoint::Past(of)) => match get(&of) {
                            Some(of) => (loan, Some(Repoint::Past(of))),
                            None => (loans.get(&of)?, Some(Repoint::Given)),
                        },
                        r => (loan, r),
                    };
                    let loan = super::loanstate::Loan {
                        base: set(&loan.base),
                        behind: set(&loan.behind),
                        via: set(&loan.via),
                        past: (loan.past.iter())
                            .map(|s| Spot {
                                base: set(&s.base),
                                path: s.path.clone(),
                            })
                            .collect(),
                        below: (loan.below.iter())
                            .filter_map(|b| {
                                Some(super::loanstate::Below {
                                    of: get(&b.of)?,
                                    ..*b
                                })
                            })
                            .collect(),
                        // One whose loan the body does not reach is told by this one's node.
                        may: (loan.may.iter())
                            .filter_map(|((g, by), s)| {
                                let s = Spot {
                                    base: set(&s.base),
                                    path: s.path.clone(),
                                };
                                let here = |x| get(x).or_else(|| get(l));
                                Some(((here(g)?, here(by)?), s))
                            })
                            .collect(),
                        repoint,
                        ..loan.clone()
                    };
                    Some((get(l)?, loan))
                })
                .collect(),
            loan_ends: rekey(loan_ends, get),
            loan_gens: both(loan_gens),
            // Uninitialised storage stays so inside: the closure may run before code here sets it.
            out_refs: both(out_refs),
            shared: shared.and_then(|s| get(&s)),
            // A captured capability or closure may carry the stand-in for an unseen backing:
            // inside, it reaches the captured copies of what it reaches here.
            unseen: RefCell::new(
                (unseen.borrow().iter())
                    .map(|(&u, s)| {
                        let nodes = s.nodes.iter().filter_map(early).collect();
                        let met = BTreeSet::new();
                        (u, StandIn { nodes, met })
                    })
                    .collect::<StandIns>(),
            ),
        }
    }
}

/// The capture set of an enclosing `with`'s `finally`, pending while its body runs (R-Migrate).
pub(super) struct Cleanup {
    /// The handler, as diagnostics name it.
    pub(super) handler: String,
    /// Its instance node, whose origins are what its fields borrow.
    pub(super) node: usize,
    /// The fields `finally` reads.
    pub(super) fields: Vec<Param>,
    /// Whether `finally` reads the handler's state: names a field, or enters its own clauses.
    pub(super) reads_state: bool,
    /// The capabilities `finally` names (of Δ_inst, and its own): it uses them after the body,
    /// wherever the task has moved (R-ShareCap).
    pub(super) tokens: Vec<(String, CapInfo)>,
}

/// An `on_abort` guard in force: it runs when an abort to a handler below its site's level
/// crosses it, and is checked there, on the state that abort reaches it in (`Checker::unwind`).
pub(super) struct GuardFrame {
    pub(super) guard: Rc<Guard>,
    /// The guarded expression's id: a canonical consumer's argument stands there.
    pub(super) expr: ExprId,
    /// Locals the guard consumes, on every path through it or on some.
    pub(super) consumed: BTreeSet<usize>,
    /// Locals the guard uses where it runs: those it names or consumes, but a copy local it
    /// only assigns before reading (`walk::assigned_first`), whose old value it never sees.
    pub(super) touched: BTreeSet<usize>,
    /// The capabilities its cleanup uses, by uid, named or resolved lexically (R-Migrate).
    pub(super) caps: BTreeSet<usize>,
    /// Where it is written: its check at an abort point inside the guarded expression runs in
    /// that context (`Ctx::enter_lex`).
    pub(super) site: Rc<LexMark>,
    /// Whether an abort point ran it; a guard no abort crosses is checked where it is written.
    pub(super) ran: bool,
}

/// A `with_lock` whose callback's body is being run (`Checker::run_closure_here`): it ends
/// where the body does, and on an abort out of the body after the guards inside it and before
/// any guard or `with` exit outside it (`Checker::unwind`; W-ClosureBorrow clause 9).
pub(super) struct LockRun {
    /// `Ctx::scopes`'s length and the level at the call: what is inside is the body's.
    pub(super) scopes: usize,
    pub(super) level: Level,
    /// The callback's parameter, then the stand-ins of the payload and of what it borrows.
    pub(super) lent: Vec<usize>,
    /// The payload's parts, and what each reached before the body ran.
    pub(super) before: Vec<(usize, BTreeSet<usize>)>,
    /// The nodes of the backings the payload's owners brought.
    pub(super) brought: BTreeSet<usize>,
    /// The loans a capture may have been given that the holder's `&mut`s may hold, and where
    /// there are any those it does: the lent parts hold them in the body, which stored none.
    pub(super) given: BTreeSet<usize>,
    /// What the borrow of the mutex holds.
    pub(super) mutex: BTreeSet<usize>,
    /// The storage lent, and where it may lie past a handle.
    pub(super) holder: BTreeSet<usize>,
    pub(super) landings: Vec<super::places::Landing>,
    /// The body's end, and the call.
    pub(super) end: Span,
    pub(super) span: Span,
}

/// The lexical context of a point (research/run-order.md §4.1): what its names resolve to and
/// what encloses it, as the length of each of `Ctx`'s lexical stacks and the value of each
/// lexical scalar there. Code that runs at another point than where it is written (a guard
/// at an abort point) runs in its own site's context: `Ctx::enter_lex` cuts every stack back
/// to the mark, `Ctx::leave_lex` restores it. `Ctx::lex_mark` names every field of `Ctx`, so
/// a field added there must be classified as lexical or not.
pub(super) struct LexMark {
    pub(super) scopes: usize,
    layers: usize,
    guards: usize,
    locks: usize,
    withs: usize,
    answers: usize,
    with_scopes: usize,
    pub(super) pending: usize,
    /// By value, as the exits' target below: a body run at its call sees its literal's
    /// activations and returns to its own caller (W-ClosureBorrow clause 4), so a guard outside
    /// the call, run at an abort inside the body, is cut back to its own.
    active: Vec<String>,
    cleanups: usize,
    beside: (usize, Option<Par>),
    loops: usize,
    block_ends: usize,
    live: Vec<LiveRange>,
    pub(super) level: Level,
    shield: Option<Level>,
    unsafe_depth: usize,
    guard_scope: Option<usize>,
    ret_ty: Option<Ty>,
    body_scope: usize,
}

/// What `Ctx::enter_lex` took off `Ctx` to enter a mark, which `Ctx::leave_lex` puts back.
pub(super) struct LexTail {
    scopes: Vec<Scope>,
    layers: Vec<NameLayer>,
    guards: Vec<GuardFrame>,
    locks: Vec<Rc<LockRun>>,
    withs: Vec<Level>,
    answers: Vec<(Level, Ty, Option<usize>)>,
    with_scopes: Vec<usize>,
    pending: Vec<usize>,
    active: Vec<String>,
    cleanups: Vec<Cleanup>,
    beside: Beside,
    loops: Vec<LoopTarget>,
    block_ends: Vec<(usize, Point, Span)>,
    live: Vec<LiveRange>,
    level: Level,
    shield: Option<Level>,
    unsafe_depth: usize,
    guard_scope: Option<usize>,
    ret_ty: Option<Ty>,
    body_scope: usize,
}

impl Ctx {
    /// The lexical context here.
    pub(super) fn lex_mark(&self) -> LexMark {
        let Ctx {
            scopes,
            layers,
            guards,
            locks,
            withs,
            answers,
            with_scopes,
            pending,
            active,
            cleanups,
            beside,
            loops,
            block_ends,
            live,
            level,
            shield,
            unsafe_depth,
            guard_scope,
            ret_ty,
            body_scope,
            // The code unit's own context, the same at every point of it.
            clause: _,
            self_ty: _,
            resume_ty: _,
            resume_eff: _,
            own_cap: _,
            resume_site: _,
            self_fields: _,
            self_state: _,
            self_deps: _,
            self_stands: _,
            self_backs: _,
            inst_states: _,
            inst_nodes: _,
            delta_nodes: _,
            outer_nodes: _,
            frame: _,
            answer: _,
            referents: _,
            cap_index: _,
            unit_caps: _,
            seats: _,
            uninit_captures: _,
            closure_stores: _,
            param_foots: _,
            named: _,
            fixed_params: _,
            reentry: _,
            out_params: _,
            out_referents: _,
            guard_lands: _,
            // What the check found so far, whatever the point: nodes and their facts.
            locals: _,
            has_children: _,
            callbacks: _,
            pins: _,
            resumed: _,
            fields: _,
            call_args: _,
            builtin_operands: _,
            nodes: _,
            ghosts: _,
            entry_terms: _,
            ensures: _,
            subjects: _,
            subject_lets: _,
            literals: _,
            literal_lets: _,
            destroyed_tparams: _,
            stored_tparams: _,
            destroy_pools: _,
            pool_glue: _,
            cap_writes: _,
            held_out: _,
            handed: _,
            region_writes: _,
            raw_writes: _,
            unsafe_code: _,
            unsafe_store: _,
            unfollowed: _,
            region_locals: _,
            escaped: _,
        } = self;
        LexMark {
            scopes: scopes.len(),
            layers: layers.len(),
            guards: guards.len(),
            locks: locks.len(),
            withs: withs.len(),
            answers: answers.len(),
            with_scopes: with_scopes.len(),
            pending: pending.len(),
            active: active.clone(),
            cleanups: cleanups.len(),
            beside: (beside.withs.len(), beside.par.clone()),
            loops: loops.len(),
            block_ends: block_ends.len(),
            live: live.clone(),
            level: *level,
            shield: *shield,
            unsafe_depth: *unsafe_depth,
            guard_scope: *guard_scope,
            ret_ty: ret_ty.clone(),
            body_scope: *body_scope,
        }
    }

    /// Enters the context `m` marks, which encloses this point: what is inside it is taken
    /// off, to be put back by `leave_lex`.
    pub(super) fn enter_lex(&mut self, m: &LexMark) -> LexTail {
        let LexMark {
            scopes,
            layers,
            guards,
            locks,
            withs,
            answers,
            with_scopes,
            pending,
            active,
            cleanups,
            beside,
            loops,
            block_ends,
            live,
            level,
            shield,
            unsafe_depth,
            guard_scope,
            ret_ty,
            body_scope,
        } = m;
        LexTail {
            scopes: self.scopes.split_off(*scopes),
            layers: self.layers.split_off(*layers),
            guards: self.guards.split_off(*guards),
            locks: self.locks.split_off(*locks),
            withs: self.withs.split_off(*withs),
            answers: self.answers.split_off(*answers),
            with_scopes: self.with_scopes.split_off(*with_scopes),
            pending: self.pending.split_off(*pending),
            active: std::mem::replace(&mut self.active, active.clone()),
            cleanups: self.cleanups.split_off(*cleanups),
            beside: Beside {
                withs: self.beside.withs.split_off(beside.0),
                par: std::mem::replace(&mut self.beside.par, beside.1.clone()),
            },
            loops: self.loops.split_off(*loops),
            block_ends: self.block_ends.split_off(*block_ends),
            live: std::mem::replace(&mut self.live, live.clone()),
            level: std::mem::replace(&mut self.level, *level),
            shield: std::mem::replace(&mut self.shield, *shield),
            unsafe_depth: std::mem::replace(&mut self.unsafe_depth, *unsafe_depth),
            guard_scope: std::mem::replace(&mut self.guard_scope, *guard_scope),
            ret_ty: std::mem::replace(&mut self.ret_ty, ret_ty.clone()),
            body_scope: std::mem::replace(&mut self.body_scope, *body_scope),
        }
    }

    /// Leaves the context `enter_lex` entered, putting back what it took off.
    pub(super) fn leave_lex(&mut self, t: LexTail) {
        let LexTail {
            scopes,
            layers,
            guards,
            locks,
            withs,
            answers,
            with_scopes,
            pending,
            active,
            cleanups,
            beside,
            loops,
            block_ends,
            live,
            level,
            shield,
            unsafe_depth,
            guard_scope,
            ret_ty,
            body_scope,
        } = t;
        self.scopes.extend(scopes);
        self.layers.extend(layers);
        self.guards.extend(guards);
        self.locks.extend(locks);
        self.withs.extend(withs);
        self.answers.extend(answers);
        self.with_scopes.extend(with_scopes);
        self.pending.extend(pending);
        self.active = active;
        self.cleanups.extend(cleanups);
        self.beside.withs.extend(beside.withs);
        self.beside.par = beside.par;
        self.loops.extend(loops);
        self.block_ends.extend(block_ends);
        self.live = live;
        self.level = level;
        self.shield = shield;
        self.unsafe_depth = unsafe_depth;
        self.guard_scope = guard_scope;
        self.ret_ty = ret_ty;
        self.body_scope = body_scope;
    }

    /// What storage node `x` holds, which a write through it reaches (`mut_reach`): its
    /// origins, of an element range what the storage it lies in holds (its origins say what it
    /// depends on), and of the handler's state, which in a clause or `finally` holds none of what
    /// its fields borrow but the loan of it (decision 1460), `*self`, what they borrow.
    pub(super) fn held_in<'f>(&self, flow: &'f Flow, x: usize) -> Cow<'f, BTreeSet<usize>> {
        if self.is_element(x) {
            // A storage that depends on itself (R-Escape clause 4), one node standing for it and for
            // what it holds, does not hold itself by that mark; another it may lie in may hold it.
            let held = (self.element_storage(x))
                .flat_map(|s| flow.origins(s).iter().copied().filter(move |&o| o != s))
                .collect();
            return Cow::Owned(held);
        }
        match (self.self_state == Some(x), self.self_deps) {
            (true, Some(d)) if !flow.origins(x).contains(&d) => {
                Cow::Owned(flow.origins(x).iter().copied().chain([d]).collect())
            }
            _ => Cow::Borrowed(flow.origins(x)),
        }
    }

    /// Whether a store through a place or a call's `&mut` may land in node `x`: storage, but no
    /// mutex's holder node, which is written only under its lock, and that judges the store
    /// (R-Store clause 2). A shape, an instance and a perform site's frame hold nothing.
    pub(super) fn stored_into(&self, x: usize) -> bool {
        !self.loan_marker(x)
            && !self.shape_node(x)
            && !matches!(
                self.locals[x].kind,
                LocalKind::Holder | LocalKind::Instance | LocalKind::Frame
            )
    }

    /// Whether node `o` is a loan or a loan's dead generation: no storage, which no check of
    /// what a value may borrow counts (an ended loan is reported where it is used).
    pub(super) fn loan_marker(&self, o: usize) -> bool {
        matches!(self.locals[o].kind, LocalKind::Loan | LocalKind::Lent)
            || self.ended_loan(o).is_some()
    }

    /// The loan `o` is the dead generation of, if it is one.
    pub(super) fn ended_loan(&self, o: usize) -> Option<usize> {
        self.nodes.loan_gens.get(&o).copied()
    }

    /// The regions whose storage the code local `id` stands for writes when it runs: a
    /// closure's or a `held` task's body, the clauses of the capability instances whose node
    /// it is (R-Spawn). A cross-thread child's are R-Spawn's at its spawn.
    pub(super) fn held_puts(&self, id: usize) -> HeldPuts {
        let l = &self.locals[id];
        if l.elsewhere {
            return HeldPuts::default();
        }
        let mut out = l
            .closure
            .as_deref()
            .map_or_else(HeldPuts::default, |c| HeldPuts {
                all: c.puts.clone(),
                captured: c.captured_puts.clone(),
            });
        for (_, c) in self.caps() {
            if c.node == Some(id) {
                out.all.extend(c.puts.iter().cloned());
                out.captured.extend(c.puts.iter().cloned());
            }
        }
        out
    }

    /// The node standing for every earlier value of local `id`, or every earlier variant of
    /// variant node `id`, which stays dead. An earlier value has the local's type: code that ran
    /// on it before it died (a clause entered while a handler's fields borrowed it) judged it,
    /// and is judged again, by that type (`StateMarks::fields`, R-Migrate).
    pub(super) fn generation(&mut self, id: usize) -> usize {
        if let Some(&g) = self.nodes.gens.get(&id) {
            return g;
        }
        let g = self.locals.len();
        let l = &self.locals[id];
        let (kind, ty) = if l.kind == LocalKind::Variant {
            (LocalKind::Replaced, Ty::Unit)
        } else {
            (LocalKind::Generation, l.ty.clone())
        };
        let gl = LocalInfo {
            ty,
            ..LocalInfo::node(&l.name, kind, l.level)
        };
        self.locals.push(gl);
        self.nodes.gens.insert(id, g);
        if self.locals[id].kind == LocalKind::Loan {
            self.nodes.loan_gens.insert(g, id);
        }
        g
    }

    /// R-Store clause 6 and R-HandOut clause 2, one judgment of a value leaving this code by any
    /// route into storage that outlives it (a hand-out, a store into handler storage or through
    /// an `&mut` parameter): the first of the `nodes` it reaches that does not outlive the code,
    /// owned on every path into here or not (one moved on some path may be live on another).
    /// What outlives it: what its arguments referred to at entry (`referents`), what the fields
    /// borrow (all `self_deps` reaches in `flow` but storage of this code) and the backings of the owners they hold
    /// (`self_backs`), a Δ_inst instance or its state, the nodes beside them (`outer_nodes`), a
    /// loan or a shape, an element range or a mutex's holder, which is where its mutex is (what
    /// those reach is judged); the handler's state and the perform site's frame where `allow`
    /// admits them. Never a local or a parameter.
    pub(super) fn left_behind(
        &self,
        flow: &Flow,
        mut nodes: impl Iterator<Item = usize>,
        allow: OpResult,
    ) -> Option<usize> {
        let mut behind = (self.self_deps).map_or_else(BTreeSet::new, |d| flow.reach(&[d].into()));
        // A store already made there, by an earlier iteration of a loop, puts no storage of this
        // code past `self`.
        behind.retain(|&o| {
            Some(o) != self.answer
                && !matches!(
                    self.locals[o].kind,
                    LocalKind::Var(_)
                        | LocalKind::SelfField { .. }
                        | LocalKind::Pending
                        | LocalKind::Child
                        | LocalKind::Frame
                        | LocalKind::Instance
                        | LocalKind::State
                )
        });
        nodes.find(|&o| {
            !(behind.contains(&o)
                || self.referents.contains(&o)
                || self.self_backs.contains(&Some(o))
                || self.inst_nodes.contains(&o)
                || self.inst_states.contains(&o)
                || self.outer_nodes.contains(&o)
                || self.loan_marker(o)
                || self.shape_node(o)
                || self.nodes.elements.contains_key(&o)
                || self.locals[o].kind == LocalKind::Holder
                || (allow.state && Some(o) == self.self_state)
                || (allow.frame && self.is_frame(o)))
        })
    }

    /// A new `Element` node for elements `lo..hi` of the storage at the fields `within` of
    /// `of`, its bounds ghost terms fixed here, as a call lends it (`lend_elements`) or writes
    /// one slot of it (R-Footprint clause 1, `slot_range`).
    pub(super) fn element_node(
        &mut self,
        flow: &mut Flow,
        (of, within): (BTreeSet<usize>, Rc<[Step]>),
        (lo, hi): (Affine, Affine),
        ty: Ty,
        span: Span,
    ) -> usize {
        let mut ghost = |a: Affine| {
            let g = Term::Ghost(self.ghosts.len());
            self.ghosts.push(Ty::Fixed(IntTy::Usize));
            flow.facts.assume(factstate::Atom::Eq(Affine::term(g), a));
            Affine::term(g)
        };
        let (lo, hi) = (ghost(lo), ghost(hi));
        let id = self.locals.len();
        // Diagnostics name the elements by the local whose storage they lie in (`v[..]`).
        let var = |&&o: &&usize| matches!(self.locals[o].kind, LocalKind::Var(_));
        let name = match of.iter().find(var).or_else(|| of.iter().next()) {
            Some(&o) => format!("{}[..]", self.locals[o].label()),
            None => "element".to_string(),
        };
        let info = LocalInfo::new(&name, LocalKind::Element, ty, self.level, span);
        self.locals.push(info);
        // Until its loans say more, at the fields named, or anywhere there.
        let spot = Spot {
            base: (of.iter().copied())
                .filter(|&o| self.locals[o].kind != LocalKind::Loan)
                .collect(),
            path: match within.is_empty() {
                true => vec![Step::Any],
                false => within.to_vec(),
            },
        };
        let at = [spot].into();
        let range = ElementRange {
            starts: BTreeSet::new(),
            site: None,
            of,
            within,
            at,
            lo,
            hi,
        };
        self.nodes.elements.insert(id, range);
        id
    }

    /// `origins` and every node they reach, an `Element` node standing for its elements: what
    /// lies behind it (the storage it lends from) is not reached through it (R-Disjoint).
    pub(super) fn reach_atoms(&self, flow: &Flow, origins: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut work: Vec<usize> = origins.iter().copied().collect();
        while let Some(o) = work.pop() {
            if seen.insert(o) && !self.is_element(o) {
                work.extend(flow.origins(o).iter().copied());
            }
        }
        seen
    }

    /// What code handed `origins` may read and store on: `reach_atoms`, and what the storage
    /// each `Element` node among them lies in holds, of which it reads some.
    pub(super) fn reach_handed(&self, flow: &Flow, origins: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut seen = self.reach_atoms(flow, origins);
        let mut work: Vec<usize> = (seen.iter().copied())
            .filter(|&o| self.is_element(o))
            .collect();
        while let Some(e) = work.pop() {
            for s in self.element_storage(e) {
                for o in self.reach_atoms(flow, flow.origins(s)) {
                    if seen.insert(o) && self.is_element(o) {
                        work.push(o);
                    }
                }
            }
        }
        seen
    }

    /// The storage element node `e` lies in, through each view it may be a range of.
    pub(super) fn element_storage(&self, e: usize) -> impl Iterator<Item = usize> + '_ {
        (self.element_ancestors(e).into_iter())
            .flat_map(|x| &self.nodes.elements[&x].of)
            .copied()
            .filter(|&x| !self.loan_marker(x) && !self.is_element(x))
    }

    /// Whether node `x` is the perform site's frame, or a clause parameter's referent in it.
    pub(super) fn is_frame(&self, x: usize) -> bool {
        Some(x) == self.frame
            || (self.clause.as_ref()).is_some_and(|c| c.clause_param_refs.values().any(|&r| r == x))
    }
    /// R-Footprint clause 4: a write that may change a shape in `targets` (`retire_variants`)
    /// changes one behind each `&mut` parameter it could be written through at entry.
    pub(super) fn note_shape_write(&mut self, targets: &BTreeSet<usize>) {
        for pf in &mut self.param_foots {
            if !pf.written.is_disjoint(targets) {
                pf.moves = true;
            }
        }
    }

    /// The backings of the region owners a value holding `origins` is, holds or borrows
    /// (R-Owner clause 5): the `Alloc` capabilities in scope whose instance it may enter. A new
    /// owner's origins are its backing's instance node (`check_owner_new`), which goes wherever
    /// the value goes: a move, the value of a block, guard, branch or call, a holder, a borrow.
    /// None for an owner whose backing is not in view (a parameter's; R-Owner clause 7).
    pub(super) fn backings<'c>(
        &'c self,
        flow: &Flow,
        origins: &BTreeSet<usize>,
    ) -> Vec<&'c CapInfo> {
        let reached = flow.reach(origins);
        self.scope_caps()
            .map(|(_, c)| c)
            .filter(|c| {
                c.sig.role == Role::Alloc
                    && c.node.is_some_and(|o| {
                        reached.contains(&o) && self.may_enter(flow, None, origins, &reached, o)
                    })
            })
            .collect()
    }

    /// Whether a value holding `origins` (what node `of` depends on, with `of`), which reach
    /// `reached`, may enter instance node `o`: `o` is among `origins`, or a node it reaches
    /// depends on `o` other than to outlive it (`enters`).
    pub(super) fn may_enter(
        &self,
        flow: &Flow,
        of: Option<usize>,
        origins: &BTreeSet<usize>,
        reached: &BTreeSet<usize>,
        o: usize,
    ) -> bool {
        (origins.contains(&o) && of.is_none_or(|p| self.enters(p, o)))
            || (reached.iter()).any(|&n| flow.origins(n).contains(&o) && self.enters(n, o))
    }

    /// The capabilities in scope, once per instance.
    pub(super) fn scope_caps(&self) -> impl Iterator<Item = (&str, &CapInfo)> {
        let mut seen = BTreeSet::new();
        self.scoped_caps().filter(move |(_, c)| seen.insert(c.uid))
    }

    /// Whether what depends on node `from` may enter instance node `to`, which it has among its
    /// origins. A state depends on its instance only to outlive it, and is as portable as its
    /// capability says (`unportable_states`); an instance's portability already includes its
    /// Δ_inst's (`CapSig::portable_state`). Every other dependency on an instance is a use of
    /// it: an owner allocating through its backing, a closure performing on a captured token,
    /// an instance holding such a value in its fields.
    fn enters(&self, from: usize, to: usize) -> bool {
        let caps = || self.scoped_caps().map(|(_, c)| c);
        match self.locals[from].kind {
            LocalKind::State => false,
            LocalKind::Instance => !caps()
                .filter(|t| t.node == Some(to))
                .any(|t| caps().any(|c| c.node == Some(from) && c.reach.contains_key(&t.uid))),
            _ => true,
        }
    }

    /// The type of the storage node `x` stands for, as what a borrow may point into or be stored
    /// in: `LocalInfo::storage_ty`'s, or a stand-in's, the pointee of the borrow position it is typed by
    /// (`receive`). `None` where one type does not say: a by-value parameter's referent stands
    /// for what several positions point to, and a `resume` value's for all it reaches
    /// (`LocalInfo::whole`). An element range a call lent is storage of the elements' type
    /// (`lend_elements`); one a call writes a slot of has none.
    pub(super) fn stood_ty(&self, x: usize) -> Option<&Ty> {
        let l = &self.locals[x];
        match (l.kind, l.ty()) {
            (LocalKind::Referent, Ty::Borrow(_, t, _)) if !l.whole => Some(t),
            (LocalKind::Element, t) if *t != Ty::Unit => Some(t),
            _ => l.storage_ty(),
        }
    }
    /// The storage node `x` is the current variant node of, if it is one (`variant_node`).
    pub(super) fn variant_of(&self, x: usize) -> Option<usize> {
        (self.locals[x].kind == LocalKind::Variant)
            .then(|| (self.nodes.variants.iter()).find(|&(_, &v)| v == x))
            .flatten()
            .map(|(&s, _)| s)
    }
    /// The name each node an `inside` list may name goes by in this unit: a capability
    /// parameter's instance and state, a borrow parameter's referents, a portable callback
    /// parameter's captures (`NodeFacts::inside_names`); and each capability parameter's
    /// `CapInfo::inside`, the nodes its bound names (R-Held clause 5). `caps` are scope 0's,
    /// with their bounds and (instance, state) nodes.
    pub(super) fn bind_inside(
        &mut self,
        (caps, bounds, nodes): (&[CapParam], &[CapBound], &[(usize, usize)]),
        (params, referents): (&[Param], &[std::ops::Range<usize>]),
    ) {
        let mut names = BTreeMap::new();
        for (p, &(n, s)) in caps.iter().zip(nodes) {
            names.insert(n, Inside::Name(p.name.clone()));
            names.insert(s, Inside::Name(p.name.clone()));
        }
        for (p, r) in params.iter().zip(referents) {
            if matches!(&p.ty, Ty::Borrow(..)) || matches!(&p.ty, Ty::Fn(cb) if cb.portable) {
                names.extend(r.clone().map(|id| (id, Inside::Name(p.name.clone()))));
            }
        }
        for (i, b) in bounds
            .iter()
            .enumerate()
            .filter(|(_, b)| !b.inside().is_empty())
        {
            let named = (names.iter())
                .filter(|(_, x)| b.inside().contains(*x))
                .map(|(id, _)| *id)
                .collect();
            if let Some(Binding::Cap(c)) = self.scopes[0].binding_mut(i) {
                c.inside = Rc::new(named);
            }
        }
        self.nodes.inside_names = names;
    }
}

/// What a loop pass that is not the last is undone of (`Checker::check_loop`): the nodes it
/// declared (the first `n0` locals stay; the pass's ids are reused by the next), what it
/// pushed onto outer scopes (`<held task>`, which the next pass declares again:
/// `Carried`), and the accumulations a pass may only add to on the way to the fixpoint.
/// `Ctx::pass_mark` names every field of `Ctx`, so a field added there must say how a pass is
/// undone of it (decision 688's class: state a pass leaves behind, naming nodes the next pass
/// reuses).
pub(super) struct PassMark {
    n0: usize,
    owner_tys: Vec<(usize, Ty)>,
    scope_lens: Vec<usize>,
    callbacks: BTreeMap<String, Edges>,
    pins: BTreeMap<String, Pin>,
    resumed: Option<Edges>,
    escaped: BTreeSet<(usize, usize)>,
    closure_stores: usize,
}

impl Ctx {
    /// The state a loop pass starts from, whose first `n0` locals are the loop's outer ones.
    pub(super) fn pass_mark(&self, n0: usize) -> PassMark {
        let Ctx {
            locals,
            scopes,
            callbacks,
            pins,
            resumed,
            escaped,
            closure_stores,
            // Nodes by id: the pass's are dropped (`NodeFacts::retain_below`).
            nodes: _,
            // Only ever set: a pass's children leave it true, which only costs a scan.
            has_children: _,
            // Lexical: a pass leaves them as it found them.
            guards: _,
            locks: _,
            layers: _,
            withs: _,
            answers: _,
            with_scopes: _,
            pending: _,
            active: _,
            cleanups: _,
            beside: _,
            loops: _,
            block_ends: _,
            live: _,
            level: _,
            shield: _,
            unsafe_depth: _,
            guard_scope: _,
            // The code unit's own context.
            clause: _,
            self_ty: _,
            resume_ty: _,
            resume_eff: _,
            own_cap: _,
            resume_site: _,
            self_fields: _,
            self_state: _,
            self_deps: _,
            self_stands: _,
            self_backs: _,
            inst_states: _,
            inst_nodes: _,
            delta_nodes: _,
            outer_nodes: _,
            frame: _,
            answer: _,
            referents: _,
            cap_index: _,
            unit_caps: _,
            seats: _,
            uninit_captures: _,
            param_foots: _,
            named: _,
            fixed_params: _,
            reentry: _,
            out_params: _,
            out_referents: _,
            guard_lands: _,
            ret_ty: _,
            body_scope: _,
            // Monotone, and named by terms, expressions, types or captures, never by a pass's
            // nodes: what an undone pass added a later one adds again or subsumes.
            fields: _,
            call_args: _,
            builtin_operands: _,
            ghosts: _,
            entry_terms: _,
            ensures: _,
            subjects: _,
            subject_lets: _,
            literals: _,
            literal_lets: _,
            destroyed_tparams: _,
            stored_tparams: _,
            destroy_pools: _,
            pool_glue: _,
            cap_writes: _,
            held_out: _,
            handed: _,
            region_writes: _,
            raw_writes: _,
            unsafe_code: _,
            unsafe_store: _,
            unfollowed: _,
            region_locals: _,
        } = self;
        PassMark {
            n0,
            owner_tys: (locals.iter().enumerate())
                .filter(|(_, l)| matches!(l.ty, Ty::Owner(..)))
                .map(|(id, l)| (id, l.ty.clone()))
                .collect(),
            scope_lens: scopes.iter().map(|s| s.len()).collect(),
            callbacks: callbacks.clone(),
            pins: pins.clone(),
            resumed: *resumed,
            escaped: escaped.clone(),
            closure_stores: closure_stores.as_ref().map_or(0, std::cell::Cell::get),
        }
    }

    /// Undoes a loop pass back to `m`. Of what came before it, a pass only grows an owner's
    /// release list in its type; the rest it may change is restored.
    pub(super) fn undo_pass(&mut self, m: &PassMark) {
        let n0 = m.n0;
        self.locals.truncate(n0);
        let rl = self.region_locals.get_mut();
        rl.read = rl.read.min(n0);
        for (id, t) in &m.owner_tys {
            self.locals[*id].set_ty(t.clone());
        }
        self.scopes.truncate(m.scope_lens.len());
        for (s, &n) in self.scopes.iter_mut().zip(&m.scope_lens) {
            s.truncate(n);
        }
        self.nodes.retain_below(n0);
        self.callbacks.clone_from(&m.callbacks);
        self.pins.clone_from(&m.pins);
        self.resumed = m.resumed;
        self.escaped.clone_from(&m.escaped);
        if let Some(s) = &self.closure_stores {
            s.set(s.get().min(m.closure_stores));
        }
    }
}

impl Ctx {
    /// Local `id`, already made, names region `r`.
    pub(super) fn set_region(&mut self, id: usize, r: Option<RegionId>) {
        let rl = self.region_locals.get_mut();
        if let Some(r) = &r
            && id < rl.read
        {
            rl.by.entry(r.name().to_string()).or_default().insert(id);
        }
        self.locals[id].region = r;
    }

    /// The last local naming region `r` that `pick` takes.
    pub(super) fn last_region_local(
        &self,
        r: &str,
        mut pick: impl FnMut(usize) -> bool,
    ) -> Option<usize> {
        let mut rl = self.region_locals.borrow_mut();
        let n = self.locals.len();
        rl.read = rl.read.min(n);
        while rl.read < n {
            let id = rl.read;
            if let Some(g) = &self.locals[id].region {
                rl.by.entry(g.name().to_string()).or_default().insert(id);
            }
            rl.read += 1;
        }
        let named =
            |&id: &usize| id < n && self.locals[id].region.as_ref().is_some_and(|x| x.is(r));
        (rl.by.get(r)?.iter().rev().copied())
            .filter(named)
            .find(|&id| pick(id))
    }
}

impl Ctx {
    /// Whether a `return` here leaves a `par` branch: it returns from the clause or `finally`
    /// the `par` is written in, not from a closure body run there.
    pub(super) fn returns_out_of_par(&self) -> bool {
        matches!(self.beside.par, Some(Par::Branch { body, .. }) if body == self.body_scope)
    }

    /// Every binding a name may resolve to here, innermost first: below a closure body's
    /// layer, its literal's bindings where they differ, then the code's own where it names them
    /// the same.
    pub(super) fn bindings(&self) -> Box<dyn Iterator<Item = &(String, Binding)> + '_> {
        let plain = self.scopes.iter().rev().flat_map(|s| s.iter().rev());
        if self.layers.is_empty() {
            return Box::new(plain);
        }
        let mut out = Vec::new();
        for i in (0..=self.scopes.len()).rev() {
            if let Some(s) = self.scopes.get(i) {
                out.extend(s.iter().rev().filter(|(n, b)| self.visible_at(i, n, b)));
            }
            for l in self.layers.iter().rev().filter(|l| l.from == i) {
                // Held last first (`run_closure_here`), so their chains run innermost first.
                out.extend((l.aliases.iter().rev()).filter(|(n, b)| self.visible_at(i, n, b)));
            }
        }
        Box::new(out.into_iter())
    }
    /// The capability bindings of `bindings`, in its order, with their names: through each
    /// scope's list of them where no closure body's layer hides any.
    pub(super) fn caps(&self) -> Box<dyn Iterator<Item = (&str, &CapInfo)> + '_> {
        if self.layers.is_empty() {
            return Box::new(self.scopes.iter().rev().flat_map(|s| s.caps().rev()));
        }
        Box::new(self.bindings().filter_map(|(n, b)| match b {
            Binding::Cap(c) => Some((n.as_str(), &**c)),
            _ => None,
        }))
    }
    /// The capability bindings of every scope, outermost first: those of
    /// `scopes.iter().flatten()`, through each scope's list of them.
    pub(super) fn scoped_caps(&self) -> impl Iterator<Item = (&str, &CapInfo)> {
        self.scopes.iter().flat_map(Scope::caps)
    }
    /// Whether binding `b` of `n` at depth `d` (below frames `d..`) is visible here: every
    /// closure body's layer starting above it names it. A task is no name but
    /// state there, which a body run at its call runs on (W-ClosureBorrow clause 4): visible at
    /// every depth.
    fn visible_at(&self, d: usize, n: &str, b: &Binding) -> bool {
        matches!(b, Binding::Local(id) if self.locals[*id].kind.deferred())
            || (self.layers.iter()).all(|l| l.from <= d || l.names.contains(n))
    }
    /// The value `name` denotes: region binders are skipped, they name no value.
    pub(super) fn lookup(&self, name: &str) -> Option<&Binding> {
        self.find_named(name, |b| (!matches!(b, Binding::Region(_))).then_some(b))
    }
    /// The name that reaches capability instance `uid` here, if one does.
    pub(super) fn cap_name(&self, uid: usize) -> Option<String> {
        (self.scopes.iter().flatten().rev())
            .find(|(n, b)| {
                matches!(b, Binding::Cap(c) if c.uid == uid)
                    && matches!(self.lookup(n), Some(Binding::Cap(d)) if d.uid == uid)
            })
            .map(|(n, _)| n.clone())
    }
    /// How diagnostics name capability write `w` of a closure written in this code.
    pub(super) fn write_name(&self, w: CapWrite) -> &str {
        match w.local() {
            Some(x) => &self.locals[x].name,
            None => "self",
        }
    }
    /// What `f` gives the first of `bindings` named `name` it gives something, found through
    /// each scope's chain of the name (`Scope::find_map`) rather than by a scan of `bindings`.
    pub(super) fn find_named<'s, T>(
        &'s self,
        name: &str,
        mut f: impl FnMut(&'s Binding) -> Option<T>,
    ) -> Option<T> {
        let key = NameKey::of(name);
        if self.layers.is_empty() {
            return (self.scopes.iter().rev()).find_map(|s| s.find_map(key, &mut f));
        }
        for i in (0..=self.scopes.len()).rev() {
            let mut g = |b: &'s Binding| self.visible_at(i, name, b).then(|| f(b)).flatten();
            if let Some(x) = self.scopes.get(i).and_then(|s| s.find_map(key, &mut g)) {
                return Some(x);
            }
            for l in self.layers.iter().rev().filter(|l| l.from == i) {
                if let Some(x) = l.aliases.find_map(key, &mut g) {
                    return Some(x);
                }
            }
        }
        None
    }
    /// The callback parameter `name` denotes, if any: a later local of the same name shadows it.
    pub(super) fn callback_of(&self, name: &str) -> Option<&str> {
        match self.lookup(name) {
            Some(Binding::Local(id)) => {
                (self.locals[*id].callback.as_deref()).filter(|g| self.callbacks.contains_key(*g))
            }
            _ => None,
        }
    }
    /// Innermost capability for `effect<args>`: the lexical resolution used by canonical
    /// consumers and by drop glue whose capabilities are not written out (`cap_of_instance`).
    pub(super) fn cap_for_effect(
        &self,
        idx: &Index<'_>,
        effect: &str,
        args: &[Ty],
    ) -> Option<&CapInfo> {
        cap_of_instance(idx, self.caps().map(|(_, c)| c), effect, args)
    }
    /// Innermost `Free` capability serving region `r`: the lexical resolution of a box's
    /// reclaim, `free⟨r⟩`, where no owner in scope frees `r` itself.
    pub(super) fn free_cap(&self, r: &str) -> Option<&CapInfo> {
        (self.caps().map(|(_, c)| c))
            .find(|c| c.sig.role.frees() && c.sig.region.as_deref() == Some(r))
    }
    pub(super) fn guarded(&self, id: usize) -> bool {
        self.guards.iter().any(|g| g.consumed.contains(&id))
    }
    /// Locals in scope: the owned fields of `self`, then every block's, outermost first, then
    /// pending values.
    pub(super) fn in_scope(&self) -> impl Iterator<Item = usize> + '_ {
        (self.self_fields.iter().flat_map(SelfFields::locals))
            .chain(self.scopes.iter().flatten().filter_map(|(_, b)| match b {
                Binding::Local(id) => Some(*id),
                _ => None,
            }))
            .chain(self.pending.iter().copied())
    }
    /// A dependency node in no scope: nothing ends or moves it but the code that owns it.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn declare_node(
        &mut self,
        flow: &mut Flow,
        kind: LocalKind,
        name: &str,
        level: Level,
        owned: bool,
        origins: BTreeSet<usize>,
    ) -> usize {
        let id = self.locals.len();
        let l = LocalInfo::node(name, kind, level);
        self.locals.push(l);
        flow.set(id, owned);
        flow.set_origins(&self.locals, id, origins);
        id
    }
}

/// `self`'s non-copy fields where `finally` or drop glue owns `self`: the `SelfField`
/// pseudo-local of each, by name.
pub(super) struct SelfFields {
    by_name: BTreeMap<String, usize>,
    /// The `copy` fields, which are no locals, by position.
    copied: Vec<(usize, Param)>,
    /// The pseudo-locals, ascending.
    ids: Vec<usize>,
}

impl SelfFields {
    pub(super) fn new(by_name: BTreeMap<String, usize>, copied: Vec<(usize, Param)>) -> SelfFields {
        let mut ids: Vec<usize> = by_name.values().copied().collect();
        ids.sort_unstable();
        SelfFields {
            by_name,
            copied,
            ids,
        }
    }
    /// The `copy` fields, by position.
    pub(super) fn copied(&self) -> &[(usize, Param)] {
        &self.copied
    }
    /// Field `f`'s pseudo-local, if it is one.
    pub(super) fn get(&self, f: &str) -> Option<usize> {
        self.by_name.get(f).copied()
    }
    /// Each field with its pseudo-local, by name.
    pub(super) fn iter(&self) -> impl Iterator<Item = (&str, usize)> {
        self.by_name.iter().map(|(f, &id)| (f.as_str(), id))
    }
    /// The pseudo-locals, ascending.
    pub(super) fn locals(&self) -> impl Iterator<Item = usize> + '_ {
        self.ids.iter().copied()
    }
}

impl GlueUse {
    pub(super) fn add(
        &mut self,
        s: &StructDecl,
        sum: std::sync::Arc<InstSummary>,
        got: Vec<CapInfo>,
    ) {
        self.own.push((s.name.clone(), Acts::own(&sum)));
        self.migrates.extend(supplied(&sum.migrates, &got));
        self.sched.extend(supplied(&sum.sched, &got));
        sum.hold_loans_at(&got, &mut self.held);
        self.loans
            .push((sum.loans.clone(), got.clone(), s.name.clone()));
        self.runs.push((sum, got));
    }

    /// What glue of the type arguments one of these glues destroys does over the capabilities
    /// it was given (`glue_instance`), which this destruction meets as its own glue's.
    pub(super) fn absorb(&mut self, nested: GlueUse) {
        self.loans.extend(nested.loans);
        self.kept.union(nested.kept);
    }
}

/// What the drop glue a destruction runs tells the destroy site, as a callee's summary tells a
/// call: each glue with the capabilities it uses, why it may migrate (R-Migrate) or reach a scheduling point
/// (R-Loan), empty if it may not (R-Bound), the receiver loans it may hold at one (`held`), and
/// per glue the loans it holds on its capability parameters with what was supplied for them
/// (R-Loan). `own`: per glue, what it does by itself (`Acts::own`). `kept`: the R-Envelope
/// records it could not judge, which the code around it exports.
#[derive(Default)]
pub(super) struct GlueUse {
    pub(super) runs: Vec<(std::sync::Arc<InstSummary>, Vec<CapInfo>)>,
    pub(super) migrates: Fact,
    pub(super) sched: Fact,
    pub(super) held: Eff,
    pub(super) loans: Vec<(Loans, Vec<CapInfo>, String)>,
    pub(super) own: Vec<(String, Acts)>,
    pub(super) kept: VecSet<Kept>,
}

/// A drop body's ghost `get` atoms, by region name, and the storage it writes.
pub(super) type GlueRegions = (BTreeSet<String>, BTreeSet<Storage>);

/// How a write set names what an `Element` node lends from (`Checker::value_writes`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Grain {
    /// Every node reached, the storage behind an `Element` node included.
    Nodes,
    /// An `Element` node stands for its elements and all reached through them alone, so that two
    /// ranges apart are apart at every depth (R-Disjoint). Whoever asks of other storage asks
    /// what the elements hold (`held_in`, `contents`).
    Atoms,
}

/// Which of a closure's writes a write set counts (`Checker::value_writes`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Writes {
    /// Every write, an owner's allocator state among them (R-Spawn, R-Par, the facts).
    All,
    /// Writes of places, which end and meet loans (R-Loan): no loan lends an owner's allocator
    /// state (R-Owner clause 12), so a write of it is none.
    Places,
    /// `Places`, but the region storage a closure writes through the handles it captured,
    /// which no loan lends either (R-Loan clause 24): what a closure's run ends loans of.
    Lent,
}

/// The region writes of a code local (`Ctx::held_puts`).
#[derive(Default)]
pub(super) struct HeldPuts {
    /// Its body's, through its parameters too.
    pub(super) all: BTreeSet<Storage>,
    /// Through its captures only: its writes through its parameters land in what a call hands
    /// it.
    pub(super) captured: BTreeSet<Storage>,
}

impl Ctx {
    /// A node `shape_exit` reports rather than the escape checks: a variant node, a generation
    /// of one, or `Shared`.
    pub(super) fn shape_node(&self, x: usize) -> bool {
        matches!(
            self.locals[x].kind,
            LocalKind::Variant | LocalKind::Shared | LocalKind::Replaced
        )
    }

    /// Handler storage seen from a clause, `finally`, drop glue or a closure inside one: the
    /// state (`self`) and what its fields borrow (`*self`), neither of which has a type of its
    /// own.
    pub(super) fn handler_storage(&self, x: usize) -> bool {
        self.self_deps == Some(x) || self.self_state == Some(x)
    }

    /// A holder position of this unit's seam (R-Store clauses 6, 14): storage outside the
    /// unit that keeps what is stored there to every exit. A received value's stand-in (a
    /// parameter's referent and those below it), handler storage, or the state of a capability
    /// this code was handed (a capability parameter's, a Δ_inst one's in handler code), which
    /// stands for that capability's positions (clause 15).
    pub(super) fn seam_position(&self, x: usize) -> bool {
        let l = &self.locals[x];
        l.kind == LocalKind::Referent
            || self.handler_storage(x)
            || l.kind == LocalKind::State
                && (self.outer_nodes.contains(&x) || self.inst_states.contains(&x))
    }

    /// The local the variable `e` names, if `e` is one.
    pub(super) fn var_local(&self, e: &Expr) -> Option<usize> {
        match &e.kind {
            ExprKind::Var(x) => match self.lookup(x) {
                Some(&Binding::Local(id)) => Some(id),
                _ => None,
            },
            _ => None,
        }
    }

    /// The local a place expression is rooted at, through fields and derefs.
    pub(super) fn place_root_local(&self, place: &Expr) -> Option<usize> {
        let mut root = place;
        while let ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) =
            &root.kind
        {
            root = b;
        }
        self.var_local(root)
    }

    /// Whether `place`, rooted at local `root`, reaches through the borrow `root` holds: its
    /// storage is the referent's, not the root's.
    pub(super) fn through_root_borrow(&self, place: &Expr, root: usize) -> bool {
        matches!(self.locals[root].ty, Ty::Borrow(..)) && !matches!(place.kind, ExprKind::Var(_))
    }

    /// Narrows the envelopes of the callback parameters `calls` to `allowed` (R-Envelope).
    pub(super) fn restrict_callbacks<'a>(
        &mut self,
        calls: impl IntoIterator<Item = &'a String>,
        allowed: Edges,
    ) {
        for g in calls {
            if let Some(e) = self.callbacks.get_mut(g) {
                *e = e.intersect(allowed);
            }
        }
    }

    /// Adds `pin` to what the code holds across its calls of the callback parameters `calls`.
    pub(super) fn pin_callbacks<'a>(
        &mut self,
        calls: impl IntoIterator<Item = &'a String>,
        pin: &Pin,
    ) {
        for g in calls {
            if self.callbacks.contains_key(g) {
                self.pins.entry(g.clone()).or_default().join(pin);
            }
        }
    }

    /// Arguments that pass a callback parameter on as it is.
    pub(super) fn callback_args(&self, args: &[Expr]) -> BTreeSet<String> {
        args.iter()
            .filter_map(|a| match &a.kind {
                ExprKind::Var(x) => self.callback_of(x).map(str::to_string),
                _ => None,
            })
            .collect()
    }

    /// Records that the values reaching `nodes` are held across a migration point of fact
    /// `why`.
    pub(super) fn mark_migrated(&self, nodes: impl IntoIterator<Item = usize>, why: &Fact) {
        let mut m = self.nodes.marks.borrow_mut();
        for n in nodes {
            let held = m.entry(n).or_default().held.get_or_insert_with(Fact::new);
            held.extend(why.iter().cloned());
        }
    }

    /// Records that the backings of the owners reaching `nodes` run here.
    pub(super) fn mark_backed(&self, nodes: impl IntoIterator<Item = usize>) {
        let mut m = self.nodes.marks.borrow_mut();
        for n in nodes {
            m.entry(n).or_default().backed = true;
        }
    }

    /// Records that the backings of the owners reaching `nodes` run here while `loans`, by
    /// instance uid, are held: their caller checks them against the backings it supplies.
    pub(super) fn mark_backed_loans(
        &self,
        nodes: impl IntoIterator<Item = usize>,
        loans: &VecSet<(usize, Hold)>,
    ) {
        let mut m = self.nodes.marks.borrow_mut();
        for n in nodes {
            m.entry(n).or_default().backed_loans.union(loans.clone());
        }
    }

    /// Records that handler-local code reads what the handler's fields borrow on another
    /// strand while the `with` body may run, at `at` (`WithFacts`, R-Spawn clause 21).
    pub(super) fn mark_beside(&self, at: Span) {
        if let Some(d) = self.self_deps {
            self.nodes
                .marks
                .borrow_mut()
                .entry(d)
                .or_default()
                .beside
                .get_or_insert(at);
        }
    }

    /// The same of a branch of a `par` beside one that resumes the body (`Marks::branched`).
    pub(super) fn mark_branched(&self, at: Span) {
        if let Some(d) = self.self_deps {
            let mut marks = self.nodes.marks.borrow_mut();
            marks.entry(d).or_default().branched.get_or_insert(at);
        }
    }

    /// The marks of `nodes`, joined (`NodeFacts::marks`): what a summary says of the storage
    /// they stand for.
    pub(super) fn marks_of(&self, nodes: impl IntoIterator<Item = usize>) -> Marks {
        let m = self.nodes.marks.borrow();
        let mut out = Marks::default();
        for n in nodes {
            if let Some(x) = m.get(&n) {
                out.join(x);
            }
        }
        out
    }

    /// What handler-local code did with the nodes its `with` names (`StateMarks`), each held
    /// fact as this code unit states it (`held`), so joining units keeps one that holds
    /// outright.
    pub(super) fn state_marks(&self) -> StateMarks {
        let unit = |n: Option<usize>| {
            let mut m = self.marks_of(n);
            m.held = m.held.as_ref().map(held);
            m
        };
        StateMarks {
            fields: unit(self.self_deps),
            owners: (self.self_backs.iter().enumerate())
                .filter_map(|(i, n)| n.map(|n| (i, unit(Some(n)))))
                .filter(|(_, m)| *m != Marks::default())
                .collect(),
        }
    }

    /// Whether node `o` is an `Element` node, standing for a range of the storage it lends
    /// from (`NodeFacts::elements`).
    pub(super) fn is_element(&self, o: usize) -> bool {
        self.nodes.elements.contains_key(&o)
    }

    /// What a write landing on `storage` writes outside the callbacks of the locks run here
    /// (`LockRun`): in one, what the payload points to is a stand-in made for its parameter, and
    /// outside it, the storage what holds the mutex reaches (R-OverflowFact clause 9).
    pub(super) fn past_payload(&self, flow: &Flow, storage: &BTreeSet<usize>) -> BTreeSet<usize> {
        let past = |run: &&Rc<LockRun>| {
            let payload = run.lent.first().map(|&y| flow.origins(y));
            (run.lent.iter().skip(1))
                .any(|x| storage.contains(x) && !payload.is_some_and(|p| p.contains(x)))
        };
        (self.locks.iter().filter(past))
            .flat_map(|run| self.past_lock(flow, &run.holder))
            .collect()
    }

    /// The storage what holds a mutex, `holder`, reaches: where a write past its payload lands.
    pub(super) fn past_lock(&self, flow: &Flow, holder: &BTreeSet<usize>) -> BTreeSet<usize> {
        (flow.reach(holder).into_iter())
            .filter(|&x| self.locals[x].kind != LocalKind::Loan)
            .collect()
    }

    /// Element node `e` and the element nodes it may lend from: a range of a view, the view's
    /// range, and so on, each view it may be a range of (empty when `e` is no element node).
    pub(super) fn element_ancestors(&self, e: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut work = vec![e];
        while let Some(x) = work.pop() {
            if let Some(r) = self.nodes.elements.get(&x)
                && !out.contains(&x)
            {
                out.push(x);
                work.extend(&r.of);
            }
        }
        out
    }

    /// `origins` with the nodes each `Element` or holder node among them depends on, through
    /// the `Element` and holder nodes those name: an `Element` node holds no storage of its own
    /// (R-Disjoint clause 1), so it ends where the storage it lends from does, and a holder node
    /// is the payload of a mutex the value holds or borrows (R-Store clause 2), so a
    /// scope end judges what holds one as holding what they hold (R-Escape clause 10).
    /// Borrowed when no origin is either.
    pub(super) fn through_held<'a>(
        &self,
        flow: &Flow,
        origins: &'a BTreeSet<usize>,
    ) -> Cow<'a, BTreeSet<usize>> {
        let held = |o: usize| self.is_element(o) || self.locals[o].kind == LocalKind::Holder;
        let mut work: Vec<usize> = origins.iter().copied().filter(|&o| held(o)).collect();
        if work.is_empty() {
            return Cow::Borrowed(origins);
        }
        let mut seen = origins.clone();
        while let Some(e) = work.pop() {
            for &o in flow.origins(e) {
                if seen.insert(o) && held(o) {
                    work.push(o);
                }
            }
        }
        Cow::Owned(seen)
    }
}

/// What code holds across its calls of one callback parameter, which moves with the task if
/// the callback moves it (R-Migrate).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Pin {
    /// Each call where something held may not move, in order: why, and the fact it holds by.
    pub(super) why: Vec<(Span, String, Fact)>,
    /// What the held values reach, and the callback parameters held: the caller checks a
    /// parameter's referent or callback among them.
    pub(super) nodes: BTreeSet<usize>,
    /// Some of `why` is what a call hands the callback (`CallbackSummary::handed`).
    pub(super) handed: bool,
    /// The same of values of these type parameters (`CallbackSummary::handed_of`).
    pub(super) handed_of: BTreeSet<String>,
    /// Some call runs under a lock (`with_lock`, R-Envelope clause 8): the closure supplied
    /// reaches no scheduling point and does not migrate the task, even through a handler it
    /// installs.
    pub(super) locked: bool,
    /// The executors, by uid (capability parameters of this code), whose tasks call it: the
    /// closure supplied takes edges only to the instance supplied for one (R-Held clause 8).
    pub(super) tasks: BTreeSet<usize>,
    /// A task of an executor this code installs itself calls it: the closure supplied, which
    /// cannot name that executor, takes no edge (R-Held clause 8).
    pub(super) task_local: bool,
    /// Its own capability parameters, by index, that some call hands an instance which may
    /// cancel it there and has no place for a clause its cleanup runs (R-FrameAlloc clause 8,
    /// R-Clause clause 13): the closure supplied does not suspend on one as cleanup.
    pub(super) quiet: BTreeSet<usize>,
    /// What the instances some call hands it, of its capability parameters, write that a value
    /// may reach (`CapInfo::reached_puts`): it runs their clauses (R-Spawn clause 26).
    pub(super) puts: BTreeSet<Storage>,
}

impl Pin {
    /// A call that hands the callback capabilities `given`, or a perform on one whose clause
    /// makes what it gives it: that one's clauses write what `given`'s do.
    pub(super) fn giving<'c>(given: impl IntoIterator<Item = &'c CapInfo>) -> Pin {
        Pin {
            puts: (given.into_iter())
                .flat_map(CapInfo::reached_puts)
                .cloned()
                .collect(),
            ..Pin::default()
        }
    }

    pub(super) fn join(&mut self, o: &Pin) {
        for w in &o.why {
            if !self.why.contains(w) {
                self.why.push(w.clone());
            }
        }
        self.nodes.extend(o.nodes.iter().copied());
        self.handed |= o.handed;
        self.handed_of.extend(o.handed_of.iter().cloned());
        self.locked |= o.locked;
        self.tasks.extend(o.tasks.iter().copied());
        self.task_local |= o.task_local;
        self.quiet.extend(o.quiet.iter().copied());
        self.puts.extend(o.puts.iter().cloned());
    }
}

/// A stand-in instance for an unseen backing (`NodeFacts::unseen`): the nodes the owner's value
/// reaches, and the points (`None`: a `with`'s) whose own check already met it there, with the
/// arguments typed, so their entry does not meet it again.
#[derive(Clone, Debug, Default)]
pub(super) struct StandIn {
    pub(super) nodes: BTreeSet<usize>,
    pub(super) met: BTreeSet<Option<ExprId>>,
}

/// The stand-ins by uid, and the least uid of each node set (`Checker::stand_in` reuses it).
#[derive(Default)]
pub(super) struct StandIns {
    by_uid: BTreeMap<usize, StandIn>,
    by_nodes: HashMap<BTreeSet<usize>, usize>,
}

impl StandIns {
    /// The least uid of a stand-in reaching exactly `nodes`.
    pub(super) fn find(&self, nodes: &BTreeSet<usize>) -> Option<usize> {
        self.by_nodes.get(nodes).copied()
    }
    pub(super) fn insert(&mut self, u: usize, s: StandIn) {
        let first = self.by_nodes.entry(s.nodes.clone()).or_insert(u);
        *first = (*first).min(u);
        self.by_uid.insert(u, s);
    }
    /// The points that met `u`: its nodes stay as inserted.
    pub(super) fn met_mut(&mut self, u: usize) -> Option<&mut BTreeSet<Option<ExprId>>> {
        self.by_uid.get_mut(&u).map(|s| &mut s.met)
    }
}

impl std::ops::Deref for StandIns {
    type Target = BTreeMap<usize, StandIn>;
    fn deref(&self) -> &Self::Target {
        &self.by_uid
    }
}

impl FromIterator<(usize, StandIn)> for StandIns {
    fn from_iter<I: IntoIterator<Item = (usize, StandIn)>>(it: I) -> Self {
        let mut out = StandIns::default();
        for (u, s) in it {
            out.insert(u, s);
        }
        out
    }
}

/// The capability of `caps`, in lookup order, that a parameter of `effect<args>` takes: the
/// first of that instance up to regions, as the run time finds it (`cap_by_effect`, core.md
/// §8.14 A3/A4), and only if its regions are `args`' too.
pub(super) fn cap_of_instance<'c>(
    idx: &Index<'_>,
    mut caps: impl Iterator<Item = &'c CapInfo>,
    effect: &str,
    args: &[Ty],
) -> Option<&'c CapInfo> {
    (caps.find(|c| c.sig.instance_of(idx, effect, args))).filter(|c| c.sig.args == args)
}

/// R-Loan at a closure or `dyn` literal's exit (`Leave::Closure`): a loan its write ended,
/// left in storage it received, which the code it is handed to cannot see. Reported at the
/// literal's parameter, where the literal is handed on, as a function's is at its declaration,
/// once per loan (`report_ended_at_exit`, by its `key`).
#[derive(Clone, Debug)]
pub(super) struct EndedAtExit {
    pub(super) span: Span,
    pub(super) msg: String,
    pub(super) notes: Vec<Note>,
    pub(super) key: (Span, Span),
}

/// A closure literal as written, kept so a call by name runs its body there, on the state at
/// the call (run-order checking): its binders, parameters, body and every name in scope at the
/// literal, which the body resolves its captures through.
pub(super) struct ClosureSite {
    pub(super) rparams: Vec<String>,
    pub(super) fty: FnTy,
    pub(super) params: Vec<Param>,
    pub(super) body: Rc<Block>,
    /// The bindings in scope at the literal, outermost first.
    pub(super) names: Vec<(String, Binding)>,
    /// The names those bindings bind: the body resolves no other one to a local.
    pub(super) visible: Rc<HashSet<String>>,
    /// The regions activated at the literal (`with r { … }`).
    pub(super) active: Vec<String>,
}

impl ClosureSite {
    /// What each name in scope at a literal denotes there: its innermost binding, as
    /// `Ctx::lookup` resolves it (a region binder names no value, so values and regions are
    /// resolved apart), by index into `names` (bindings outermost first), innermost first. The
    /// body names a local through this alone (W-ClosureBorrow clause 5): a shadowed binding is
    /// named by nothing, so the literal captures it only as a dependency, and a call by name
    /// resolves through the same list.
    pub(super) fn resolved(names: &[(String, Binding)]) -> Vec<usize> {
        let mut seen = HashSet::new();
        (names.iter().enumerate().rev())
            .filter(|(_, (n, b))| seen.insert((matches!(b, Binding::Region(_)), n.as_str())))
            .map(|(i, _)| i)
            .collect()
    }

    /// The same site with its locals renamed by `f`, into a closure that captures it. A
    /// binding of what that closure does not capture (a moved value, a local whose scope has
    /// ended) binds nothing there, and its name resolves to nothing: never to a binding the
    /// code where the body runs gives that name. A capability is renamed whole, its frame
    /// capability and `inside` too (`CapInfo::remap`): a call by name runs the body in the
    /// capturing closure's numbering (decision 6863).
    fn remap(&self, f: &dyn Fn(usize) -> Option<usize>) -> ClosureSite {
        let mapped: Vec<(&String, Option<Binding>)> = (self.names.iter())
            .map(|(n, b)| {
                let b = match b {
                    Binding::Local(x) => f(*x).map(Binding::Local),
                    Binding::Cap(c) => c.remap(f).map(|c| Binding::Cap(Box::new(c))),
                    b => Some(b.clone()),
                };
                (n, b)
            })
            .collect();
        // A name whose innermost binding is gone resolves to none of its bindings.
        let gone: HashSet<&str> = (Self::resolved(&self.names).into_iter())
            .filter(|&i| mapped[i].1.is_none())
            .map(|i| mapped[i].0.as_str())
            .collect();
        let names: Vec<(String, Binding)> = (mapped.iter())
            .filter(|(n, _)| !gone.contains(n.as_str()))
            .filter_map(|(n, b)| Some(((*n).clone(), b.clone()?)))
            .collect();
        let visible = (self.visible.iter()).filter(|n| !gone.contains(n.as_str()));
        ClosureSite {
            rparams: self.rparams.clone(),
            fty: self.fty.clone(),
            params: self.params.clone(),
            body: Rc::clone(&self.body),
            names,
            visible: Rc::new(visible.cloned().collect()),
            active: self.active.clone(),
        }
    }
}

/// A token a closure may perform on: one it captures, or one that token's handler is given
/// (`ClosureSig::cap_tokens`).
#[derive(Clone)]
pub(super) struct CapToken {
    pub(super) name: String,
    pub(super) uid: usize,
    pub(super) level: Level,
    pub(super) sig: Rc<CapSig>,
}

#[derive(Clone)]
pub(super) struct ClosureSig {
    /// Its effect where a call runs it, but for what it does through its own capability
    /// parameters: that is the effect of what a call supplies, taken there (R-Call).
    pub(super) eff: Eff,
    /// Captured locals the body names.
    pub(super) captured: Vec<(String, Ty)>,
    /// The fields of `self` the body names (`self_fields_named`).
    pub(super) self_fields: BTreeSet<String>,
    /// Captured capabilities the body uses, by name, with the fact that the token is not
    /// portable (R-Bound).
    pub(super) cap_sigs: Vec<(String, Rc<CapSig>, Fact)>,
    /// The captured capabilities' tokens and those their handlers are given, recorded where
    /// the literal is built, since a later binding may shadow either name (R-Migrate clause
    /// 12, decision 13692).
    pub(super) cap_tokens: Vec<CapToken>,
    /// Captured callback parameters, transitively: their captures are unknown here, so the
    /// closure is not portable (R-Spawn, R-Migrate).
    pub(super) opaque: Vec<String>,
    /// Captured callback parameters, transitively, the `portable` ones too: what one enters
    /// only the code that supplies it tells (R-NoReentry).
    pub(super) unseen: Vec<String>,
    /// The enclosing function's callback envelopes, as narrowed by calls in the body.
    pub(super) callbacks: BTreeMap<String, Edges>,
    /// What the body holds across its calls of the enclosing function's callbacks (R-Migrate).
    pub(super) pins: BTreeMap<String, Pin>,
    /// Storage of the enclosing code the body writes, transitively through captured closures
    /// (R-Spawn).
    pub(super) writes: BTreeSet<CapWrite>,
    /// Captured `&mut` locals, and borrows of a mutex, the body only reads through
    /// (R-Footprint clause 2): it writes nothing by them (R-Loan clause 13).
    pub(super) read_only: BTreeSet<usize>,
    /// Regions whose storage the body writes, transitively through captured closures, and
    /// through its parameters, in what a call hands it (R-Spawn).
    pub(super) puts: BTreeSet<Storage>,
    /// The part of `puts` it writes through what it holds: the regions its captures reach,
    /// and those no parameter names. What it is handed, its caller charges (R-Spawn).
    pub(super) captured_puts: BTreeSet<Storage>,
    /// Parameters, by index, whose referent the body may hold across a migration point, with
    /// that migration's fact in the enclosing code's terms (R-Migrate).
    pub(super) holds_params: BTreeMap<usize, Fact>,
    /// Those of them it holds across a move it makes itself, not only across its call of a
    /// callback, whose own pin carries the hold where the closure is handed on.
    pub(super) moves_params: BTreeMap<usize, Fact>,
    /// Uids of the closure's own capability parameters (`fn[a: Alloc[r]] |…|`).
    pub(super) cap_param_uids: Vec<usize>,
    /// The capabilities whose state it holds a loan of, exclusive or not, where the backing of
    /// an owner a parameter brings runs (`Marks::backed_loans`), which only its holder sees.
    pub(super) param_backs: VecSet<(usize, Hold)>,
    /// (its capability parameter, loan, node), by uid: a loan of it held where the backing of
    /// the owners the enclosing code's node holds runs, which that code cannot see.
    pub(super) own_backs: VecSet<(usize, Hold, usize)>,
    /// (callback, capability parameter of the callback's type, its own, by uid): it calls a
    /// callback it captures with its own there (`Eff::given`).
    pub(super) own_given: VecSet<(String, usize, usize)>,
    /// Whether a borrow leaves its body other than where it runs: it stores one outside it,
    /// or its result borrows the code it is written in. A call by name runs the body there;
    /// handed on, it would leave unseen (W-ClosureBorrow clause 6).
    pub(super) borrows_out: bool,
    /// Whether its body writes each shape a capture borrows into through that borrow alone, on
    /// every path (`LocalInfo::shape_lost`): run where it is handed on, it changes none of them
    /// (R-ShapeStable clause 13).
    pub(super) keeps_shapes: bool,
    /// A loan its own write ended, left in what it received (`leave_unit`): reported where it is
    /// handed on, where the code it is handed to cannot see it (R-Loan clause 11).
    pub(super) ended: Option<Rc<EndedAtExit>>,
    /// A loan its body ended, left in a capture it names (`j` of `*j = 2; k.b = Box::new(5)`):
    /// handed on, it may run again on that capture, and the code it is written in may use what
    /// the capture holds. A call by name runs the body there, which says both.
    pub(super) captures_ended: Option<Rc<EndedAtExit>>,
    /// Each value a `move(…)` list moves into it, at the literal: what it borrows and its type.
    /// A held task depends on that storage as on a borrow, even of a copy local, and writes
    /// through a moved `&mut` as through a copy it captures (R-Held clause 5).
    pub(super) moved: Vec<(BTreeSet<usize>, Ty)>,
    /// The tasks its body hands over through a capability it captures, in the enclosing code's
    /// nodes: that code holds them from the literal on (R-Held clause 6).
    pub(super) held: Vec<Task>,
    /// The enclosing code's type parameters whose values the body destroys (R-TypeBound clause
    /// 9): their glue runs wherever the closure runs, charged where that code is instantiated
    /// (R-NoAmbient clause 3), so a bound or envelope it runs under does not see it.
    pub(super) destroys: BTreeSet<String>,
    /// The literal, which a call by name runs on the state there.
    pub(super) site: Rc<ClosureSite>,
}

/// A task handed to capability `uid`'s executor (R-Held clause 5), made once where it is
/// handed over: what it holds by reference (`deps`), the copies in its frame it may write
/// through or that hold handles (each what it borrows, and its type), the types of the values
/// its frame holds (`values`: its copy and moved captures, whose regions it holds), the
/// instances it enters when it runs, the owners' backings it runs (`Eff::backs`, entered where
/// the `with` of the executor that runs it is left), its body where that code sees it (a `held`
/// argument's literal), the callback parameter whose closure handed it over out of view, if one
/// did, and where it is handed over. What depends on the code holding it (the
/// scope that holds it, what a `finally` adds, the out-of-unit test) `Checker::hold_task`
/// derives wherever code holds it: where it is handed over, and in each code a literal's body
/// leaves it to (`Ctx::held_out`, `ClosureSig::held`).
#[derive(Clone)]
pub(super) struct Task {
    pub(super) uid: usize,
    pub(super) deps: BTreeSet<usize>,
    pub(super) copies: Vec<TaskCopy>,
    pub(super) values: Vec<Ty>,
    pub(super) enters: VecSet<usize>,
    pub(super) backs: VecSet<usize>,
    pub(super) body: Option<Rc<ClosureSig>>,
    pub(super) of: Option<String>,
    pub(super) span: Span,
}

/// A value a task holds in its frame: what it holds, its type, and the way to all that leads to
/// where one is known (`Checker::way_behind`).
pub(super) type TaskCopy = (BTreeSet<usize>, Ty, Option<Route>);

impl Task {
    /// The record the code a literal is written in inherits, its nodes renamed by `g` (those
    /// it maps to nothing dropped): what the task depends on, not its body, which R-Spawn
    /// checked where it was handed over.
    pub(super) fn renamed(&self, g: &dyn Fn(usize) -> Option<usize>) -> Task {
        let names = |o: &BTreeSet<usize>| o.iter().filter_map(|&x| g(x)).collect();
        Task {
            uid: self.uid,
            deps: names(&self.deps),
            copies: (self.copies.iter())
                .map(|(o, t, _)| (names(o), t.clone(), None))
                .collect(),
            values: self.values.clone(),
            enters: self.enters.clone(),
            backs: self.backs.clone(),
            body: None,
            of: self.of.clone(),
            span: self.span,
        }
    }

    /// Whether two records hold the same task (bodies aside, which no inherited record has).
    fn same(&self, o: &Task) -> bool {
        (
            self.uid,
            &self.deps,
            &self.copies,
            &self.values,
            (&self.enters, &self.backs),
            (&self.of, self.span),
        ) == (
            o.uid,
            &o.deps,
            &o.copies,
            &o.values,
            (&o.enters, &o.backs),
            (&o.of, o.span),
        )
    }

    /// Adds the record, bodiless, to `out` (the records a literal's body leaves), once.
    pub(super) fn leave(&self, out: &mut Vec<Task>) {
        if !out.iter().any(|h| h.same(self)) {
            out.push(Task {
                body: None,
                ..self.clone()
            });
        }
    }
}

impl ClosureSig {
    /// Whether the closure may move the task while it holds what it is handed: by a migration its
    /// caller's frames see, or by one of a handler it installs, which moves its own frames and
    /// with them a parameter's referent they hold (`moves_params`).
    pub(super) fn moves_handed(&self) -> bool {
        self.eff.migrates() || !self.moves_params.is_empty()
    }
    /// Why `moves_handed` holds.
    pub(super) fn moves_handed_why(&self) -> Fact {
        let held = self.moves_params.values().flatten().cloned();
        self.eff.strict_why().into_iter().chain(held).collect()
    }
    /// Whether its code reads the environment the literal built where it was written: a
    /// captured local, capability or callback. A copy of the value still points there, so a
    /// `held` literal capturing it depends on the local holding it (R-Held clause 4).
    pub(super) fn reads_environment(&self) -> bool {
        !(self.captured.is_empty() && self.cap_sigs.is_empty() && self.opaque.is_empty())
    }

    /// The same signature with its nodes renamed by `g` (into a closure that captures it). What
    /// it writes of storage that closure does not capture (moved, so W-Move) is dropped.
    pub(super) fn remap(&self, g: &dyn Fn(usize) -> Option<usize>) -> ClosureSig {
        let ClosureSig {
            eff,
            captured,
            self_fields,
            cap_sigs,
            cap_tokens,
            opaque,
            unseen,
            callbacks,
            pins,
            writes,
            read_only,
            puts,
            captured_puts,
            holds_params,
            moves_params,
            cap_param_uids,
            param_backs,
            own_backs,
            own_given,
            borrows_out,
            keeps_shapes,
            ended,
            captures_ended,
            moved,
            held,
            destroys,
            site,
        } = self;
        ClosureSig {
            eff: eff.clone(),
            captured: captured.clone(),
            self_fields: self_fields.clone(),
            cap_sigs: cap_sigs.clone(),
            cap_tokens: cap_tokens.clone(),
            opaque: opaque.clone(),
            unseen: unseen.clone(),
            callbacks: callbacks.clone(),
            pins: (pins.iter())
                .map(|(cb, p)| {
                    let nodes = p.nodes.iter().filter_map(|&x| g(x)).collect();
                    (cb.clone(), Pin { nodes, ..p.clone() })
                })
                .collect(),
            writes: writes.iter().filter_map(|w| w.renamed(g)).collect(),
            read_only: read_only.iter().filter_map(|&x| g(x)).collect(),
            puts: puts.clone(),
            captured_puts: captured_puts.clone(),
            holds_params: holds_params.clone(),
            moves_params: moves_params.clone(),
            cap_param_uids: cap_param_uids.clone(),
            param_backs: param_backs.clone(),
            own_backs: (own_backs.iter())
                .filter_map(|&(u, h, n)| Some((u, h, g(n)?)))
                .collect(),
            own_given: own_given.clone(),
            borrows_out: *borrows_out,
            keeps_shapes: *keeps_shapes,
            ended: ended.clone(),
            captures_ended: captures_ended.clone(),
            moved: (moved.iter())
                .map(|(o, t)| (o.iter().filter_map(|&x| g(x)).collect(), t.clone()))
                .collect(),
            held: held.iter().map(|h| h.renamed(g)).collect(),
            destroys: destroys.clone(),
            site: Rc::new(site.remap(g)),
        }
    }
}

/// Storage of the code a closure is written in that its body writes (R-Spawn): a local, the
/// allocator state of the owner a local is or borrows (an allocation through it, R-Owner clause
/// 13), which is no place of the local's, the region storage the handles a local holds reach
/// (a payload, a cell), which is none either, the state of the handler it is written in, which
/// no scope names, or the storage behind a type parameter that state reaches (`BehindSelf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum CapWrite {
    Local(usize),
    Allocator(usize),
    Region(usize),
    SelfState,
    BehindSelf,
}

impl CapWrite {
    /// The same storage with its local renamed by `f`; none where `f` names none.
    pub(super) fn renamed(self, f: &dyn Fn(usize) -> Option<usize>) -> Option<CapWrite> {
        match self {
            CapWrite::Local(x) => f(x).map(CapWrite::Local),
            CapWrite::Allocator(x) => f(x).map(CapWrite::Allocator),
            CapWrite::Region(x) => f(x).map(CapWrite::Region),
            CapWrite::SelfState | CapWrite::BehindSelf => Some(self),
        }
    }

    /// The local it writes, or whose owner's allocator state or handles' storage it writes.
    pub(super) fn local(self) -> Option<usize> {
        match self {
            CapWrite::Local(x) | CapWrite::Allocator(x) | CapWrite::Region(x) => Some(x),
            CapWrite::SelfState | CapWrite::BehindSelf => None,
        }
    }
}

impl LocalInfo {
    /// Where a pending value was evaluated: what an edge diagnostic about it points at.
    pub(super) fn held_note(&self) -> Vec<Note> {
        let msg = match self.kind {
            LocalKind::Pending => {
                "evaluated here, and held until the enclosing expression takes it"
            }
            LocalKind::Child => "held from here until the `with` that runs it ends",
            LocalKind::Var(_)
            | LocalKind::Referent
            | LocalKind::SelfField { .. }
            | LocalKind::SelfState
            | LocalKind::Instance
            | LocalKind::State
            | LocalKind::Frame
            | LocalKind::Generation
            | LocalKind::Variant
            | LocalKind::Replaced
            | LocalKind::Element
            | LocalKind::Shared
            | LocalKind::Holder
            | LocalKind::Home
            | LocalKind::Lent
            | LocalKind::Loan => return Vec::new(),
        };
        (self.decl.into_iter())
            .map(|span| Note {
                span,
                msg: msg.into(),
                surface: None,
            })
            .collect()
    }
}

impl ClosureSig {
    /// The storage closure `c`'s body writes directly: the captured locals it assigns, and the
    /// stand-ins it writes through a received `&mut`, whatever copy of it (`end_loans`). Not
    /// what holds the handles it writes through, whose storage no loan lends (R-Loan clause 24).
    pub(super) fn assigned(&self) -> BTreeSet<usize> {
        (self.writes.iter())
            .filter_map(|w| match *w {
                CapWrite::Local(x) => Some(x),
                CapWrite::Allocator(_)
                | CapWrite::Region(_)
                | CapWrite::SelfState
                | CapWrite::BehindSelf => None,
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A local's kept type answer is its type's under the type parameters it was asked under:
    /// after a new type (`set_ty`, `ty_mut`) or under other type parameters it is asked again,
    /// and a stale one would answer for the old type.
    #[test]
    fn a_local_answer_goes_with_its_type_and_type_parameters() {
        let src = "struct Tok: linear { n: Int }\nfn main() -> Int { 1 }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let mut c = Checker::new(Index::new(&prog), None, None);
        let tok = Ty::Named("Tok".into(), None, Vec::new());
        let mut l = LocalInfo::node("x", LocalKind::Var(None), OUTER).with_ty(tok.clone());
        assert!(c.local_is_linear(&l));
        let bits = TyQuery::Linear.bits();
        let stamp = c.scope.tparams.stamp;
        assert_eq!(l.kept_answer(stamp, bits), Some(true));
        l.set_ty(Ty::Int);
        assert_eq!(l.kept_answer(stamp, bits), None);
        assert!(!c.local_is_linear(&l));
        *l.ty_mut() = tok;
        assert_eq!(l.kept_answer(stamp, bits), None);
        assert!(c.local_is_linear(&l));
        c.scope.tparams.push(TypeParam {
            name: "T".into(),
            bound: TypeBoundDecl::default(),
            default: None,
            span: Span::default(),
        });
        assert_eq!(l.kept_answer(c.scope.tparams.stamp, bits), None);
        assert!(c.local_is_linear(&l));
    }
}
