//! The program's declarations and the pure queries on them (one deep module): the name tables
//! (`decls`), and over them the type walks (`answers`: destruction kinds, portability, what a
//! value owns and reaches), homes, the divergence call graph (`callgraph`), the `canon`
//! resolution (`canon`), what a type carries (`shape`), the W-Type expansive uses
//! (`expansive`), the `const` graph (`constgraph`), the `canon` declarations each item enters
//! (`installs`), layouts (`layout`), and what an accepted
//! check gave the nodes a run reads. `Index::new` assembles them.

mod answers;
mod callgraph;
mod canon;
mod claims;
mod constant;
mod constgraph;
mod decls;
mod expansive;
mod installs;
mod layout;
mod shape;

use super::*;
use std::borrow::Cow;
use std::cell::OnceCell;
use std::hash::Hash;

use answers::Answers;
pub(super) use answers::{Query, Seen};
#[cfg(test)]
pub(super) use callgraph::DIVERGENCES;
pub(super) use callgraph::Divergence;
pub(super) use callgraph::{Reach, unit_bodies};
pub use canon::CANON_LIMIT;
pub(super) use canon::{Binds, Fuel, bound_text, cap_text, handler_bound_text};
pub use canon::{CanonCap, ReflField, ReflVariant, Resolved, match_pattern};
pub use claims::{ClaimCmp, ClaimRange, ClaimValue, Claims, FnClaims, Relation};
pub(super) use constant::not_frozen;
pub use constgraph::ConstGraph;
pub(super) use constgraph::fits;
pub use decls::Role;
pub(super) use decls::{Callee, CanonTable, Decls, Unit, canon_table, merged, self_head};
pub(super) use expansive::ExpansiveUse;
use expansive::expansive_uses;
pub use expansive::growing_supplies;
pub(super) use expansive::mentions;
pub use layout::{Alias, never_null};
pub(super) use shape::{Carry, Shape};

/// The op of `Alloc` that lends its clause the block of a live allocation (R-UnsafeScope
/// clause 3).
pub(super) const RESIZE_OP: &str = "resize";

/// The root an `ensures` atom names the function's result by (R-EnsureFact clause 1).
pub(super) const RESULT: &str = "result";

/// The op of `Lock` whose callback holds the lock (R-LockEnvelope).
pub(super) const WITH_LOCK_OP: &str = "with_lock";

/// Type parameter context: active type parameters in the current item, found by name through
/// `by_name` where the code that owns the list keeps one (`TParamIndex`).
#[derive(Clone, Copy)]
pub struct TParams<'a> {
    list: &'a [TypeParam],
    by_name: Option<&'a crate::fxhash::FxMap<String, usize>>,
}

impl<'a> TParams<'a> {
    /// No type parameters.
    pub const NONE: TParams<'static> = TParams {
        list: &[],
        by_name: None,
    };

    /// Each name's first position in `list`, for `indexed`.
    pub(super) fn positions(list: &[TypeParam]) -> crate::fxhash::FxMap<String, usize> {
        let mut m = crate::fxhash::FxMap::default();
        for (i, tp) in list.iter().enumerate() {
            m.entry(tp.name.clone()).or_insert(i);
        }
        m
    }

    /// `list`, found by name through `by_name`, which gives each name's first position.
    pub(super) fn indexed(
        list: &'a [TypeParam],
        by_name: &'a crate::fxhash::FxMap<String, usize>,
    ) -> Self {
        TParams {
            list,
            by_name: Some(by_name),
        }
    }
}

impl<'a> From<&'a [TypeParam]> for TParams<'a> {
    fn from(list: &'a [TypeParam]) -> Self {
        TParams {
            list,
            by_name: None,
        }
    }
}

impl<'a> From<&'a Vec<TypeParam>> for TParams<'a> {
    fn from(list: &'a Vec<TypeParam>) -> Self {
        TParams {
            list,
            by_name: None,
        }
    }
}

/// What a value owns that its destruction must reach (`Index::owns`, W-ExplicitDrop clause 1),
/// one bit per kind of thing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Owns(u16);

impl Owns {
    pub(super) const NONE: Owns = Owns(0);
    /// A struct with drop glue.
    pub(super) const GLUE: Owns = Owns(1);
    /// A struct or enum declared `linear`.
    pub(super) const LINEAR: Owns = Owns(1 << 1);
    /// A `Box` or a `dyn` box: storage `free⟨r⟩` gives back.
    pub(super) const BOX: Owns = Owns(1 << 2);
    /// An `Rc` handle, whose last destroy frees its cell.
    pub(super) const RC: Owns = Owns(1 << 3);
    /// A continuation, queue or continuation table.
    pub(super) const CONT: Owns = Owns(1 << 4);
    pub(super) const FD: Owns = Owns(1 << 5);
    /// A storage block (`Mem`).
    pub(super) const MEM: Owns = Owns(1 << 6);
    /// A tracked or pool region owner.
    pub(super) const OWNER: Owns = Owns(1 << 7);
    /// An abstract type that is not `forget`: it may hold any of the above.
    pub(super) const MAY_DROP: Owns = Owns(1 << 9);
    /// An abstract type that is not `copy`: it may hold a box.
    pub(super) const MAY_BOX: Owns = Owns(1 << 10);

    /// `needs_drop` (R-NeedsDrop): all but storage reclaim.
    pub(super) const NEEDS_DROP: Owns = Owns(!(Self::BOX.0 | Self::MAY_BOX.0));
    /// `owns_cont`.
    pub(super) const CONTS: Owns = Owns(Self::CONT.0 | Self::MAY_DROP.0);
    /// `owns_owner`.
    pub(super) const OWNERS: Owns = Owns(Self::OWNER.0 | Self::MAY_DROP.0);
    /// Region storage a value may own, which an allocator made and a region gives back: a box,
    /// an `Rc` cell, a block, what drop glue frees (a `Buf`'s elements), what an abstract type
    /// may hold (R-Escape clause 1, R-HandOut clause 5).
    pub(super) const STORAGE: Owns = Owns(
        Self::BOX.0 | Self::RC.0 | Self::MEM.0 | Self::GLUE.0 | Self::MAY_DROP.0 | Self::MAY_BOX.0,
    );
    /// What `discard` of a linear value may not give up below itself, since it runs nothing
    /// (R-Linear clause 5): all but the linear values discarded with it and the continuations
    /// `CONTS` reports, so a kind added later is rejected until it says otherwise.
    pub(super) const RUN: Owns =
        Owns(!(Self::LINEAR.0 | Self::FD.0 | Self::MEM.0 | Self::CONT.0 | Self::MAY_DROP.0));
    /// What destroying a value runs code for: glue, a free, a release (`Index::destroy_calls`).
    const CALLS: Owns = Owns(Self::GLUE.0 | Self::BOX.0 | Self::RC.0 | Self::OWNER.0);

    fn when(self, b: bool) -> Owns {
        if b { self } else { Owns::NONE }
    }
    pub(super) fn any(self, mask: Owns) -> bool {
        self.0 & mask.0 != 0
    }
    fn is_empty(self) -> bool {
        self.0 == 0
    }
}

impl std::ops::BitOr for Owns {
    type Output = Owns;
    fn bitor(self, o: Owns) -> Owns {
        Owns(self.0 | o.0)
    }
}

/// Whether `t` names a type parameter, at any depth.
pub(super) fn names_param(t: &Ty) -> bool {
    match t {
        Ty::Param(_) => true,
        Ty::Owner(_, _, ts) => ts.iter().any(names_param),
        _ => t.args().any(|(_, a)| names_param(a)),
    }
}

/// Whether a generic handler's clause reads a value of type `t` by the place of its one own
/// loan (R-Loan clause 20): a type naming a type parameter, or a view of plain values (a byte
/// view among them), whose referent holds no borrow and no code, as a borrow of a type
/// parameter's value at that type would be. A `Waker` runs code, so a view of them is no such.
pub(super) fn lends_its_place(t: &Ty) -> bool {
    names_param(t)
        || matches!(t, Ty::Borrow(_, b, _)
            if matches!(&**b, Ty::Slice(e) if matches!(**e, plain_ty!()) && **e != Ty::Waker))
}

/// A struct or enum declared with type parameters `tparams`, at type arguments `args`: its
/// declared field types instantiated (`subst_for`).
pub(super) struct Instance<'a> {
    tparams: &'a [TypeParam],
    args: &'a [Ty],
    sub: OnceCell<Vec<(String, Ty)>>,
}

impl<'a> Instance<'a> {
    pub(super) fn new(tparams: &'a [TypeParam], args: &'a [Ty]) -> Self {
        Instance {
            tparams,
            args,
            sub: OnceCell::new(),
        }
    }
    /// The substitution, built once and only if a field needs it.
    pub(super) fn sub(&self) -> &[(String, Ty)] {
        self.sub.get_or_init(|| subst_for(self.tparams, self.args))
    }
    /// Declared field type `t` here. A field of a type parameter's type is that argument,
    /// borrowed: a walk through nested instances (`Option<Option<T>>`) copies nothing.
    pub(super) fn field<'t>(&'t self, t: &'t Ty) -> Cow<'t, Ty> {
        // A bare name is a type parameter until `fill_homes` makes it a `Param` (`subst_ty`).
        let param = match t {
            Ty::Param(p) => Some(p.as_str()),
            Ty::Named(p, None, ts) if ts.is_empty() => Some(p.as_str()),
            _ => None,
        };
        if let Some(p) = param
            && let Some(i) = TypeParam::types(self.tparams).position(|tp| tp.name == *p)
        {
            return Cow::Borrowed(self.args.get(i).unwrap_or(t));
        }
        subst_cow(t, self.sub())
    }
}

pub(super) fn tp_lookup<'a>(tps: TParams<'a>, n: &str) -> Option<&'a TypeParam> {
    match tps.by_name {
        Some(m) => m.get(n).map(|&i| &tps.list[i]),
        None => tps.list.iter().find(|tp| tp.name == n),
    }
}

/// Storage a handle may reach or a write may touch: a region's, the allocator state of a
/// region owner (an arena's bump pointer and chunk list, a pool's free list and table), which
/// every allocation through the owner writes and no handle into the region reaches (R-Owner
/// clause 5, §4 `Loc::Allocator`), or the storage behind a type parameter's values, which code
/// checked under that parameter cannot name: whatever regions its instantiation reaches
/// (R-Spawn clause 12).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Storage {
    Region(String),
    Allocator(String),
    Param(String),
}

impl Storage {
    /// The region, unless this is a type parameter's storage.
    pub(super) fn region(&self) -> Option<&str> {
        match self {
            Storage::Region(r) | Storage::Allocator(r) => Some(r),
            Storage::Param(_) => None,
        }
    }
    /// This storage in another unit's regions: `f` renames a region; a type parameter's
    /// storage is the same in both.
    pub(super) fn map_region(&self, f: impl FnOnce(&str) -> String) -> Storage {
        match self {
            Storage::Region(r) => Storage::Region(f(r)),
            Storage::Allocator(r) => Storage::Allocator(f(r)),
            Storage::Param(t) => Storage::Param(t.clone()),
        }
    }
}

impl Role {
    /// The owner's own storage a use of its token for `role` writes (R-Owner clause 12): `alloc`
    /// (an allocation or resize) writes its allocator state, `Storage::Allocator`, one storage
    /// node that no handle into the region reaches; `free` writes nothing (an owner gives
    /// storage back only at its release, §4). The one definition of that write: the token's
    /// `writes_state`, and so its portability (`owner_cap`, R-ShareCap clause 1), and what a
    /// direct use writes (`owner_puts`) both read it.
    pub(in crate::check) fn owner_state_write(self, region: &str) -> Option<Storage> {
        (self == Role::Alloc).then(|| Storage::Allocator(region.to_string()))
    }
}

/// `type T` for a type parameter's storage and `allocator r` for an owner's, as interfaces and
/// messages print them.
impl fmt::Display for Storage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Storage::Region(r) => f.write_str(r),
            Storage::Allocator(r) => write!(f, "allocator {r}"),
            Storage::Param(t) => write!(f, "type {t}"),
        }
    }
}

/// Ordered as printed, so interfaces list regions, allocators and type parameters together; no
/// region name contains a space, so none compares equal to another kind's storage.
impl Ord for Storage {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        fn bytes(s: &Storage) -> (&'static [u8], &[u8]) {
            match s {
                Storage::Region(r) => (b"", r.as_bytes()),
                Storage::Allocator(r) => (b"allocator ", r.as_bytes()),
                Storage::Param(t) => (b"type ", t.as_bytes()),
            }
        }
        let ((a0, a1), (b0, b1)) = (bytes(self), bytes(o));
        a0.iter().chain(a1).cmp(b0.iter().chain(b1))
    }
}

impl PartialOrd for Storage {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}

pub(super) fn tp_destr(tp: &TypeParam) -> Destr {
    let d = tp.bound.destr.unwrap_or(Destr::Destruct);
    if tp.bound.copy { Destr::Forget } else { d }
}

pub(super) use crate::syntax::subst_for;

/// `t` with `sub` substituted (`subst_for`); `t` itself when there is nothing to substitute.
fn subst_cow<'t>(t: &'t Ty, sub: &[(String, Ty)]) -> Cow<'t, Ty> {
    if sub.is_empty() {
        Cow::Borrowed(t)
    } else {
        Cow::Owned(t.subst_ty(sub))
    }
}

/// The prelude's allocation request (decision 653).
pub const LAYOUT: &str = "Layout";

/// Which `canon` bound lends out of a type parameter's values (`Index::canon_lender`): the
/// parameter it bounds, the op whose result may borrow an argument naming it, that argument, and
/// where the bound is written.
#[derive(Clone, Copy, Debug)]
pub(super) struct Lender<'a, 'p> {
    pub param: &'a str,
    pub op: &'p str,
    pub arg: &'p str,
    pub span: Span,
}

/// What the checker knows of a program beyond its declarations' tables (`Decls`, which it
/// derefs to): the facts derived from them (resolved bounds, homes, finite monomorphisation,
/// the fields drop glue consumes), the type walks and their memos, the divergence call graph,
/// and what an accepted check gave the nodes a run reads (`with_literals`). Built from finished
/// parts; the one fact computed on it is `consumed`, a fixpoint of its own walks.
pub struct Index<'p> {
    decls: Decls<'p>,
    /// Each `bound` item resolved (`resolve_bound`), by name.
    bounds: NameMap<'p, Bound>,
    /// Each function's `with B` resolved, by function name.
    fn_bounds: NameMap<'p, Bound>,
    /// What the divergence call graph decides (`call_graph`), at its first query: declaration
    /// lookups and type queries need none of it.
    divergence: std::sync::OnceLock<std::sync::Arc<Divergence>>,
    /// Each type's carrier shape (`carrier_shape`), at its first query.
    pub(super) shapes: std::sync::RwLock<crate::fxhash::FxMap<Ty, std::sync::Arc<Shape>>>,
    /// Each type walk's root answer (`asked`) and each type's drop glue (`glue_of`), at its
    /// first query.
    answers: std::sync::RwLock<Answers>,
    /// The well-formed result facts of each function and op declaring any, at their first
    /// query (`Checker::promise_of`): a body's returns owe exactly what its calls assume.
    promises: std::sync::OnceLock<Promises>,
    /// What native code may assume of each function's values (`fn_claims`), at the first query.
    claims: std::sync::OnceLock<crate::fxhash::FxMap<Box<str>, Arc<FnClaims>>>,
    /// The drives (`resume`, `cancel`) of every clause body, at their first query: those in
    /// tail position (`tail_drives`) and those outside it and outside closures, whose drive loop
    /// runs the clause a resumed or cancelled body suspends on again above its own
    /// (R-FrameAlloc clauses 6 and 8).
    drives: std::sync::OnceLock<ClauseDrives>,
    /// W-Type: uses that make monomorphisation unbounded. While there are any, type queries
    /// cut recursion at a declaration rather than at an instance, so they terminate.
    expansive: std::sync::Arc<[ExpansiveUse]>,
    /// What the checker gave the nodes a run or native lowering reads (`with_literals`: an
    /// accepted check's `Report::literals`): an unsuffixed integer's fixed width (R-IntLit,
    /// decision 392), absent for an `Int`, a `dyn` literal's capture types (R-Dyn), and the
    /// `with`/`loop`/`let` types lowering reads.
    pub(super) literals: Cow<'p, Literals>,
    /// Whether a check accepted the program (`with_literals`), so no access of a run can reach
    /// what ended (invariant 2): the interpreter reuses ended slots only then (decision 4444).
    checked: bool,
    /// The structs and enums whose values carry a home (`homed`).
    homed: NameSet<'p>,
    /// The homed structs a field of which holds their home's owner (`syntax::owner_field`).
    owned: NameSet<'p>,
    /// The fields of generic structs whose drop glue consumes them, linear whatever the
    /// arguments, by struct and field index (`decide_consumed`, R-Kinds clauses 4–6).
    consumed: crate::fxhash::FxSet<(&'p str, usize)>,
}

/// What declares result facts (R-EnsureFact clauses 1, 7): a function, or an effect's op.
#[derive(Clone, Copy)]
pub(in crate::check) enum PromiseKey<'a> {
    Fn(&'a str),
    Op(&'a str, &'a str),
}

/// The positions of the well-formed `ensures` atoms of each function, and of each op by
/// effect, declaring any (R-EnsureFact clause 1).
#[derive(Default)]
pub(in crate::check) struct Promises {
    pub(in crate::check) fns: Formed,
    pub(in crate::check) ops: crate::fxhash::FxMap<Box<str>, Formed>,
}

/// The positions of the well-formed atoms of each declaration, by name.
pub(in crate::check) type Formed = crate::fxhash::FxMap<Box<str>, Box<[usize]>>;

impl Promises {
    /// The positions of `key`'s well-formed atoms; none for a declaration with none.
    pub(in crate::check) fn formed(&self, key: PromiseKey<'_>) -> &[usize] {
        let found = match key {
            PromiseKey::Fn(f) => self.fns.get(f),
            PromiseKey::Op(e, o) => self.ops.get(e).and_then(|ops| ops.get(o)),
        };
        found.map_or(&[], |f| f)
    }
}

/// The drives of the program's clause bodies (`Index::nesting_drive`, `Index::tail_drive`), under
/// the Fx hash: a run reads them at every clause entry and `resume`.
#[derive(Default)]
struct ClauseDrives {
    tail: crate::fxhash::FxSet<ExprId>,
    nesting: crate::fxhash::FxSet<ExprId>,
}

/// Which frames of a handler are chunks of its frame capability, its first Δ_inst `Alloc`
/// (`Index::handler_frames`; R-FrameAlloc clauses 6, 8, 11). Syntactic.
#[derive(Clone, Copy)]
pub struct HandlerFrames {
    /// The frame capability's position in Δ_inst (`Index::frame_cap`).
    pub cap: Option<usize>,
    /// A clause resumes or cancels outside its tail position: the clause runs its loop makes
    /// are chunks (clauses 6, 8).
    pub runs: bool,
}

impl HandlerFrames {
    /// The frame capability's position where the handler takes any chunk.
    pub fn taken(self) -> Option<usize> {
        self.cap.filter(|_| self.runs)
    }
}

/// What the checker gave the nodes a run or native lowering reads, by node: each instance's
/// last check records its own (`types::note_literal`, `Checker::note_let`) in its memo entry,
/// so a reused check gives them too.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Literals {
    /// R-IntLit (decision 392): each unsuffixed literal the checker typed at a fixed width.
    pub widths: HashMap<ExprId, IntTy>,
    /// Each unsuffixed float literal the checker typed `f32`; any other is `f64` (systems.md
    /// §1.7).
    pub f32s: HashSet<ExprId>,
    /// R-Dyn: each `dyn` closure literal's captures' types (by the closure's node), in
    /// `dyn_capture_names` order and its code unit's terms, which lay out its box
    /// (`Index::dyn_layout`).
    pub dyns: HashMap<ExprId, Vec<Ty>>,
    /// The type of each `with`, `canon` installation and `loop`, in its code unit's terms (its
    /// type parameters, and region names as its binders spell them; `!` when no path leaves it
    /// normally): lowering allocates a `with`'s answer slot and a `loop`'s result before it
    /// lowers their bodies.
    pub exprs: HashMap<ExprId, Ty>,
    /// The region each `let` owner binds, by its initialiser: its name, or `a#2` when it reuses
    /// a region name of its code unit; `exprs`' types name it so.
    pub lets: HashMap<ExprId, String>,
    /// The type each `let` binds, by its initialiser; `None` where two instances' checks gave
    /// it different types.
    pub let_tys: HashMap<ExprId, Option<Ty>>,
    /// R-Array: the element type of each array literal and `array_repeat` call, in its code
    /// unit's terms, whose layout lays out the array's elements in a run (`Index::array_elem`);
    /// and each `ptr_offset` and `ptr_tag` call's pointee, whose slots it steps and whose
    /// alignment frees a foreign pointer's mark bits.
    pub elems: HashMap<ExprId, Ty>,
    /// R-FrameAlloc clauses 5 and 12: each call on a call-graph cycle with an S edge, and each
    /// `dyn` call with one, whose callee's frame is a chunk taken from the `Alloc` the call
    /// supplies for the callee's first one, at the call, by the interpreter and native code
    /// alike: the call's capability argument supplying that `Alloc`. Under the Fx hash: a run
    /// reads it at every call (`Index::frame_arg`).
    pub frames: crate::fxhash::FxMap<ExprId, usize>,
    /// R-OverflowFact clause 13 and R-EntryFact asked at each trapping site (a `[p]` form whose
    /// built-in has a proved form): whether the facts there entailed its check on every check
    /// of it (`Checker::note_entailed`). Native lowering computes one that did as its proved
    /// form (`Index::entailed`); acceptance, the interpreter and summaries never read it.
    pub entailed: HashMap<ExprId, bool>,
}

impl Literals {
    /// Every table of `other` added to this one's.
    pub(super) fn extend(&mut self, other: &Literals) {
        self.widths
            .extend(other.widths.iter().map(|(&id, &w)| (id, w)));
        self.f32s.extend(other.f32s.iter().copied());
        (self.dyns).extend(other.dyns.iter().map(|(&id, ts)| (id, ts.clone())));
        (self.exprs).extend(other.exprs.iter().map(|(&id, t)| (id, t.clone())));
        (self.lets).extend(other.lets.iter().map(|(&id, r)| (id, r.clone())));
        (self.elems).extend(other.elems.iter().map(|(&id, t)| (id, t.clone())));
        self.frames
            .extend(other.frames.iter().map(|(&id, &j)| (id, j)));
        for (&id, &ok) in &other.entailed {
            self.note_entailed(id, ok);
        }
        for (&id, t) in &other.let_tys {
            self.let_ty(id, t.as_ref());
        }
    }

    /// Records that a check gave the `let` initialised by node `id` type `ty` (`None`: two
    /// checks disagreed), forgetting the type where an earlier check gave another.
    pub(super) fn let_ty(&mut self, id: ExprId, ty: Option<&Ty>) {
        (self.let_tys.entry(id))
            .and_modify(|seen| {
                if seen.as_ref() != ty {
                    *seen = None;
                }
            })
            .or_insert_with(|| ty.cloned());
    }

    /// Records that a check found trapping site `id`'s check entailed (`ok`) or not: it stays
    /// entailed only while every check of it is.
    pub(super) fn note_entailed(&mut self, id: ExprId, ok: bool) {
        *self.entailed.entry(id).or_insert(true) &= ok;
    }
}

/// An index is its declarations extended: every lookup by name is `Decls`'.
impl<'p> std::ops::Deref for Index<'p> {
    type Target = Decls<'p>;
    #[inline]
    fn deref(&self) -> &Decls<'p> {
        &self.decls
    }
}

/// The admission predicate reads the program's effects (`crate::bound`): an index's are its
/// declarations'.
impl crate::bound::Effects for Index<'_> {
    fn effect(&self, name: &str) -> Option<&EffectDecl> {
        self.decls.effect(name)
    }
    fn effect_count(&self) -> usize {
        self.decls.effect_count()
    }
    fn declares_own(&self, e: &EffectDecl, op: &str) -> bool {
        self.decls.declares_own(e, op)
    }
}

impl<'p> Index<'p> {
    /// Name resolution only. Running an unchecked index exercises the monitors on programs the
    /// checker would reject.
    pub fn new(prog: &'p Program) -> Self {
        Index::with_parts(prog, None, None)
    }

    /// `new`, with what an earlier index of `prog` computed when known: its W-Type expansive
    /// uses (`Skeleton`) and its divergence call graph (`computed_divergence`).
    pub(super) fn with_parts(
        prog: &'p Program,
        expansive: Option<std::sync::Arc<[ExpansiveUse]>>,
        divergence: Option<std::sync::Arc<Divergence>>,
    ) -> Self {
        let decls = Decls::new(prog);
        let bounds = bound_items(&decls);
        let fn_bounds = (prog.fns.iter())
            .filter_map(|f| {
                Some((
                    f.name.as_str(),
                    resolve_bound(f.limit.as_ref()?, &bounds, &decls),
                ))
            })
            .collect();
        let homed = homed_types(&decls);
        let owned = owned_types(&decls, &homed);
        let expansive = expansive.unwrap_or_else(|| expansive_uses(&decls).into());
        let mut idx = Index {
            decls,
            bounds,
            fn_bounds,
            divergence: divergence.map_or_else(std::sync::OnceLock::new, std::sync::OnceLock::from),
            shapes: Default::default(),
            answers: Default::default(),
            drives: std::sync::OnceLock::new(),
            promises: std::sync::OnceLock::new(),
            claims: std::sync::OnceLock::new(),
            expansive,
            literals: Cow::Owned(Literals::default()),
            checked: false,
            homed,
            owned,
            consumed: Default::default(),
        };
        idx.decide_consumed();
        // The walks `decide_consumed` asked read the consumed fields as they were being decided.
        idx.forget_answers();
        idx
    }
    /// Every declaration's well-formed result facts, parsed by `parse` at the first query.
    pub(in crate::check) fn promises(&self, parse: impl FnOnce() -> Promises) -> &Promises {
        self.promises.get_or_init(parse)
    }
    /// The fixed width of unsuffixed literal `e`, when the checked program types it at one
    /// (R-IntLit, decision 392). `None` reads it as an `Int`, which is all an unchecked index
    /// knows.
    pub fn literal(&self, e: &Expr) -> Option<IntTy> {
        self.literals.widths.get(&e.id).copied()
    }
    /// The type of unsuffixed float literal `e`: `f32` where the checker typed it so, else
    /// `f64`, all an unchecked index knows.
    pub fn float_literal(&self, e: &Expr) -> FloatTy {
        match self.literals.f32s.contains(&e.id) {
            true => FloatTy::F32,
            false => FloatTy::F64,
        }
    }
    /// The types of `dyn` closure literal `closure`'s captures as the checked program types
    /// them (R-Dyn), in its code unit's terms; `None` in an unchecked index.
    pub fn dyn_captures(&self, closure: &Expr) -> Option<&[Ty]> {
        self.literals.dyns.get(&closure.id).map(Vec::as_slice)
    }
    /// The checked type of `e`, a `with`, a `canon` installation or a `loop`; `None` in an
    /// unchecked index.
    pub fn checked_ty(&self, e: &Expr) -> Option<&Ty> {
        self.literals.exprs.get(&e.id)
    }
    /// The region identity the owner bound by the `let` initialised by `init` has in the types
    /// `checked_ty` returns.
    pub fn binder_region(&self, init: &Expr) -> Option<&str> {
        self.literals.lets.get(&init.id).map(String::as_str)
    }
    /// The type the `let` initialised by `init` binds, when every check of its code gave it
    /// the same one (the metamorphic "annotate the inferred type" property reads it).
    pub fn let_ty(&self, init: &Expr) -> Option<&Ty> {
        self.literals.let_tys.get(&init.id)?.as_ref()
    }
    /// The element type of array literal or `array_repeat` call `e` as the checked program
    /// types it (R-Array), or the pointee of `ptr_offset` or `ptr_tag` call `e`, in its code
    /// unit's terms; `None` in an unchecked index.
    pub fn array_elem(&self, e: &Expr) -> Option<&Ty> {
        self.literals.elems.get(&e.id)
    }
    /// The capability argument of call `e` whose `Alloc` its callee's frame is a chunk of, when
    /// it takes one (R-FrameAlloc clauses 5 and 12: the `Alloc` supplied for the callee's first);
    /// never in an unchecked index.
    pub fn frame_arg(&self, e: &Expr) -> Option<usize> {
        self.literals.frames.get(&e.id).copied()
    }
    /// Whether every check of trapping site `e` found its check entailed (`Literals::entailed`):
    /// native lowering computes it as its proved form; never in an unchecked index.
    pub fn entailed(&self, e: &Expr) -> bool {
        self.literals.entailed.get(&e.id) == Some(&true)
    }
    /// The frame capability of the frames code with capability parameters `caps` makes where
    /// their number is not static, its first `Alloc` (R-FrameAlloc): a callee's on a suspending
    /// call cycle (clause 5), a `dyn` type's (clause 12), a handler's Δ_inst (clauses 6, 8).
    pub fn frame_cap(&self, caps: &[CapParam]) -> Option<usize> {
        (caps.iter()).position(|p| self.role(&p.effect) == Role::Alloc)
    }
    /// Which of handler `h`'s frames are chunks of its frame capability (`HandlerFrames`).
    pub fn handler_frames(&self, h: &HandlerDecl) -> HandlerFrames {
        HandlerFrames {
            cap: self.frame_cap(&h.caps),
            runs: (h.clauses.iter()).any(|cl| super::walk::drives_outside_tail(&cl.body)),
        }
    }
    /// Whether `e` is a drive outside the tail position of the clause body it is written in
    /// (R-FrameAlloc clauses 6 and 8): the clause a body it resumes or cancels suspends on
    /// runs above the one driving it, its frame a chunk of the handler's first Δ_inst `Alloc`.
    pub fn nesting_drive(&self, e: &Expr) -> bool {
        self.nesting_drive_at(e.id)
    }
    /// `nesting_drive` of the expression `id`.
    pub fn nesting_drive_at(&self, id: ExprId) -> bool {
        self.clause_drives().nesting.contains(&id)
    }
    /// Whether any clause body drives outside its tail position (`nesting_drive`): where none
    /// does, no clause's frame nests.
    pub fn any_nesting_drive(&self) -> bool {
        !self.clause_drives().nesting.is_empty()
    }
    /// Whether `e` is a drive in the tail position of a clause body (`tail_drives`): it goes
    /// back to the loop that ran its clause.
    pub fn tail_drive(&self, e: &Expr) -> bool {
        self.clause_drives().tail.contains(&e.id)
    }
    fn clause_drives(&self) -> &ClauseDrives {
        self.drives.get_or_init(|| {
            let mut d = ClauseDrives::default();
            for h in self
                .program()
                .handlers
                .iter()
                .chain(&self.program().canon_bounds)
            {
                for cl in &h.clauses {
                    let (tail, in_closure) = super::walk::drive_positions(&cl.body);
                    super::walk::walk_block(&cl.body, &mut |e| {
                        if matches!(e.kind, ExprKind::Resume(..) | ExprKind::Cancel(_))
                            && !tail.contains(&e.id)
                            && !in_closure.contains(&e.id)
                        {
                            d.nesting.insert(e.id);
                        }
                    });
                    d.tail.extend(tail);
                }
            }
            d
        })
    }
    /// This index, reading literals as `literals` says (an accepted check's table).
    pub fn with_literals(mut self, literals: Cow<'p, Literals>) -> Self {
        self.literals = literals;
        self.checked = true;
        self
    }
    /// The literals table this index reads (`with_literals`): a kept test's key reads the run
    /// facts in it (`kept::outcomes`).
    pub(crate) fn literals(&self) -> &Literals {
        &self.literals
    }
    /// Whether a check accepted the program this index reads (`with_literals`).
    pub fn checked(&self) -> bool {
        self.checked
    }
    /// Whether monomorphisation is finite: no W-Type expansive use.
    pub(super) fn finite(&self) -> bool {
        self.expansive.is_empty()
    }
    /// The W-Type expansive uses, shared.
    pub(super) fn expansive(&self) -> std::sync::Arc<[ExpansiveUse]> {
        std::sync::Arc::clone(&self.expansive)
    }

    /// `fields_at` of a value whose home is `home` (R-Home): its fields' home-relative regions
    /// are that home.
    pub(crate) fn fields_homed(&self, n: &str, home: Option<&str>, args: &[Ty]) -> Option<Vec<Ty>> {
        let fields = self.fields_at(n, args)?;
        Some(match home {
            Some(h) => fields.iter().map(|t| t.subst_region(HOME, h)).collect(),
            None => fields,
        })
    }
    /// The bound function `f` declares with `with B` (R-Residual), resolved once: what the
    /// checker holds its body and its callers' supplies to, and what the `effect-row` monitor's
    /// frame for its activation reads.
    pub fn fn_bound(&self, f: &str) -> Option<&Bound> {
        self.fn_bounds.get(f)
    }
    /// The `bound` item named `n`, resolved.
    pub fn named_bound(&self, n: &str) -> Option<&Bound> {
        self.bounds.get(n)
    }
    /// Bound expression `e` resolved: its terms met, each `bound` name by its item, each
    /// `names` list as the ops its effects declare (`bound::Names`), an omitted component
    /// unconstrained. A name W-Name rejects (no such bound, or one defined through itself)
    /// stands for the unbounded bound.
    pub fn resolve_bound(&self, e: &BoundExpr) -> Bound {
        resolve_bound(e, &self.bounds, self)
    }

    /// What effect `effect`'s linked handler runs beyond its own atom (W-Root clause 6), as
    /// effect names and ground atoms: each root capability it takes with that root handler's
    /// row, and the declared row of each linked extern its clauses call. The interpreter
    /// charges it on each op of the model the root installs in its place, as R-BoundSupply
    /// charges the capability's clause row.
    pub fn linked_row(&self, effect: &str) -> (Vec<&'p str>, Ground) {
        let Some(link) = self.foreign_handler(effect, Foreign::Link) else {
            return (Vec::new(), Ground::NONE);
        };
        let mut names: BTreeSet<&'p str> = BTreeSet::new();
        let mut ground = Ground::NONE;
        for cp in &link.caps {
            if let Some(r) = prelude::root(&cp.effect, &[]) {
                names.insert(r.effect.name());
                ground = ground.union(r.ground());
            }
        }
        let bodies = (link.clauses.iter().map(|c| &c.body)).chain(&link.finally);
        for b in bodies {
            walk_block(b, &mut |e| {
                if let ExprKind::Call { callee, .. } = &e.kind
                    && let Some(x) = self.extern_decl(callee)
                {
                    for a in x.row.iter().flatten() {
                        match GroundAtom::from_name(a) {
                            Some(g) => ground = ground.with(g),
                            None => _ = names.insert(a.as_str()),
                        }
                    }
                }
            });
        }
        (names.into_iter().collect(), ground)
    }

    /// The type parameters among `tps` closed in a code unit whose capability parameters are
    /// `caps` (R-ShapeStable clause 12): that code borrows a place of such a type only where
    /// its own typing gives it that type, never a part inside a value of one, so clauses 10 and
    /// 11 read one as a part with none of its own (`may_borrow_into_shape`). `borrow_free`
    /// answers, at a call, whether the instantiation gives a parameter a type holding no borrow.
    pub(super) fn closed_params<'a>(
        &self,
        tps: &'a [TypeParam],
        caps: &[CapParam],
        borrow_free: impl Fn(&TypeParam) -> bool,
    ) -> Vec<&'a str> {
        (self.closed_but_lent(tps, caps, borrow_free).into_iter())
            // Lent out of by no other parameter's `canon` bound: `K: canon(KRef2<T>)` whose op
            // lends its `&T` argument lends an `&Int` out of a `T` (R-shape-canon-other-param,
            // `raw`); `Iterator<T>` and `Fn(&T)` bounds lend none.
            .filter(|tp| self.canon_lender(tps, &tp.name).is_none())
            .map(|tp| tp.name.as_str())
            .collect()
    }
    /// The type parameters among `tps` that `closed_params` would close but for another
    /// parameter's `canon` bound lending out of them, each with that lender (`canon_lender`).
    pub(super) fn lent_params<'a>(
        &self,
        tps: &'a [TypeParam],
        caps: &[CapParam],
        borrow_free: impl Fn(&TypeParam) -> bool,
    ) -> Vec<(&'a str, Lender<'a, 'p>)> {
        (self.closed_but_lent(tps, caps, borrow_free).into_iter())
            .filter_map(|tp| Some((tp.name.as_str(), self.canon_lender(tps, &tp.name)?)))
            .collect()
    }
    /// `closed_params` before the lending filter.
    fn closed_but_lent<'a>(
        &self,
        tps: &'a [TypeParam],
        caps: &[CapParam],
        borrow_free: impl Fn(&TypeParam) -> bool,
    ) -> Vec<&'a TypeParam> {
        (TypeParam::types(tps))
            // No borrow inside: kept for R-shape-generic-iter-not-owned and
            // R-shape-generic-cursor-inst-borrow; no program found fires a monitor without it.
            .filter(|tp| tp.bound.owned || borrow_free(tp))
            // No `canon` or `reflect` bound: `canon KRef<T>` or a field loop lends an `&Int` out
            // of a `T` (R-shape-generic-bridge-canon, `raw`; R-shape-generic-bridge-reflect).
            .filter(|tp| tp.bound.canon.is_empty() && tp.bound.reflect.is_none())
            // Named by no capability parameter: a `KRef<T>` capability lends an `&Int` out of a
            // `T` (R-shape-generic-bridge-elem-push, `raw`).
            .filter(|tp| {
                !(caps.iter()).any(|c| c.effect_args.iter().any(|(t, _)| mentions(t, &tp.name)))
            })
            .collect()
    }
    /// The first parameter among `tps` whose `canon` bound lends out of a value of type
    /// parameter `tp` (`canon_lends`), with that op and its argument.
    fn canon_lender<'a>(&self, tps: &'a [TypeParam], tp: &str) -> Option<Lender<'a, 'p>> {
        (TypeParam::types(tps)).find_map(|k| {
            (k.bound.canon.iter()).find_map(|c| {
                let (op, arg) = self.canon_lends(c, &k.name, tp)?;
                Some(Lender {
                    param: &k.name,
                    op,
                    arg,
                    span: c.span,
                })
            })
        })
    }
    /// The op of bound `canon(c)` on type parameter `k` whose result may borrow an argument
    /// whose type, with the bound's arguments in, names type parameter `tp` (R-ShapeStable
    /// clause 12), with that argument: one its declared origins name, or any argument of a
    /// result declaring none, which may borrow the perform site's frame (R-HandOut clauses 5,
    /// 6). An unlent result (`Iterator::next`, `Fn`'s `call`, R-HandOut clause 7) borrows none,
    /// and the receiver's type names `k`.
    fn canon_lends(&self, c: &CanonBound, k: &str, tp: &str) -> Option<(&'p str, &'p str)> {
        let e = self.effect_decl(&c.effect)?;
        let mut params = TypeParam::types(&e.tparams);
        let this = params.next()?;
        let mut sub = vec![(this.name.as_str(), Ty::Param(k.to_string()))];
        let mut args = c.args.iter();
        for p in params {
            let t = match (args.next(), &p.default) {
                (Some((t, _)), _) => t.clone(),
                (None, Some((d, _))) => d.subst_ty(&sub),
                (None, None) => Ty::Unit,
            };
            sub.push((p.name.as_str(), t));
        }
        (e.ops.iter()).find_map(|o| {
            let lends = |name: &str| match o.ret.declared_origins() {
                Some(d) => d.iter().any(|x| x.path[0] == name),
                None => !self.unlent_op(e, o),
            };
            (o.params.iter())
                .find(|p| lends(&p.name) && mentions(&p.ty.subst_ty(&sub), tp))
                .map(|p| (o.name.as_str(), p.name.as_str()))
        })
    }
    /// R-HandOut clause 7: whether op `o` of trait effect `e` declares a result holding no
    /// borrow but through the effect's type parameters, which `Self` determines (R-Canon
    /// clause 1): it lends nothing of the perform site's frame or of the handler's state.
    pub(super) fn unlent_op(&self, e: &EffectDecl, o: &OpDecl) -> bool {
        let plain: Vec<(&str, Ty)> = (TypeParam::types(&e.tparams))
            .map(|p| (p.name.as_str(), Ty::Unit))
            .collect();
        !self.carries_borrow(&o.ret.subst_ty(&plain))
    }
    /// What a value of declared type `ty` may carry into code handed it (R-Owner clause 8,
    /// R-BoundSupply clause 2), the type's half of the one judgement every entry into code that
    /// does not see the value, every release of a holder, hand-on and op result asks (the
    /// value's is `Checker::carried`): whether it is, holds or borrows a backed instance, an
    /// owner or `Slots` table, through any number of borrows (`Shape::handed`), holds one by
    /// value (what its release releases), or may only through a type parameter or the answer
    /// type `R` an instantiation may make one, which that instantiation judges (decisions 714,
    /// 715).
    pub(super) fn carry(&self, ty: &Ty) -> Carry {
        let shape = self.carrier_shape(ty);
        let mut names = Vec::new();
        super::tywalk::ty_params(ty, &mut names);
        Carry {
            held: shape.handed,
            owned: shape.instance,
            generic: !names.is_empty() || matches!(ty, Ty::Answer(_)),
        }
    }
    /// Whether code handed a value of declared type `ty` may run what it carries (`carry`).
    pub(super) fn may_carry(&self, ty: &Ty) -> bool {
        self.carry(ty).any()
    }
    /// `Carry::owned` for region owners alone, outside a `Mutex` (whose payload is written
    /// only under its lock, R-SharedState clause 3): storage holding one by value, whose
    /// allocator state an allocation through it writes (R-Owner clause 12).
    pub(super) fn holds_owner(&self, ty: &Ty) -> bool {
        self.carrier_shape(ty).owner
    }
    /// Whether a value of `ty` that needs no `destroy` releases an owner when it is dropped
    /// (R-Owner clause 13): it is one, or holds one in a field, a payload, an element or a
    /// mutex.
    pub(super) fn drop_releases(&self, ty: &Ty) -> bool {
        self.carrier_shape(ty).releases
    }
    /// Whether struct `n` holds a raw pointer: its fields carry the invariants its `unsafe` code
    /// relies on (a `Buf`'s `len ≤ cap`), and its elements live in storage a write may move.
    /// Whether struct `n`'s fields hold an invariant only `unsafe` code may establish: it holds
    /// a raw pointer, or it is the prelude's `Layout`, which safe code is handed and never
    /// makes (R-UnsafeScope clause 6, decision 653).
    pub fn unsafe_fields(&self, n: &str) -> bool {
        n == LAYOUT || self.raw_holding(n)
    }
    /// Whether `ty` is the prelude's `Layout`: a request, held whole by a parameter, local or
    /// operand, never inside another type (W-Type, decision 653).
    pub fn is_layout(ty: &Ty) -> bool {
        matches!(ty, Ty::Named(n, None, args) if n == LAYOUT && args.is_empty())
    }
    pub fn raw_holding(&self, n: &str) -> bool {
        (self.struct_decl(n)).is_some_and(|s| s.fields.iter().any(|f| matches!(f.ty, Ty::Ptr(..))))
    }
    pub(super) fn field_ty(&self, s: &str, args: &[Ty], f: &str) -> Option<Ty> {
        self.struct_decl(s).and_then(|s| {
            let sub = subst_for(&s.tparams, args);
            s.fields
                .iter()
                .find(|p| p.name == f)
                .map(|p| p.ty.subst_ty(&sub))
        })
    }
    /// Whether the place `fields` below a value of type `t` lies in that value's own storage:
    /// each step reads a field of a struct, none one behind a borrow, box or handle.
    pub(super) fn inline_path(&self, t: &Ty, fields: &[String]) -> bool {
        let Some((f, rest)) = fields.split_first() else {
            return true;
        };
        match t {
            Ty::Named(n, _, args) => {
                (self.field_ty(n, args, f)).is_some_and(|t| self.inline_path(&t, rest))
            }
            _ => false,
        }
    }
    /// `field_ty` of a value whose home is `home` (R-Home): the field's home-relative regions
    /// are that home.
    pub(super) fn field_ty_at(
        &self,
        s: &str,
        home: Option<&str>,
        args: &[Ty],
        f: &str,
    ) -> Option<Ty> {
        let t = self.field_ty(s, args, f)?;
        Some(match home {
            Some(r) => t.subst_region(HOME, r),
            None => t,
        })
    }
    /// Whether `s`'s fields name its home region (R-Home), so its values carry a home.
    pub fn homed(&self, s: &str) -> bool {
        self.homed.contains(s)
    }
    /// Whether `s` is a homed struct a field of which holds its home's owner (R-Home clause 15).
    pub(super) fn owned(&self, s: &str) -> bool {
        self.owned.contains(s)
    }
    /// The region owner a value of type `t` holds for its home (R-Home clause 15): an owner
    /// itself, an owned struct's owner field, directly or in a nested owned struct's, or a
    /// `Mutex`'s payload's. Its class and its release list, `home` there being that region.
    pub(super) fn home_owner(&self, t: &Ty) -> Option<(RegionClass, Vec<Ty>)> {
        match t {
            Ty::Owner(c, _, ts) => Some((*c, ts.clone())),
            Ty::Mutex(t) => self.home_owner(t),
            Ty::Named(n, Some(_), args) if self.owned(n) => {
                let s = self.struct_decl(n)?;
                let sub = subst_for(&s.tparams, args);
                (self.home_owner_fields(s).first())
                    .and_then(|f| self.home_owner(&f.ty.subst_ty(&sub)))
            }
            scalar_ty!()
            | Ty::Named(..)
            | Ty::Array(..)
            | Ty::Boxed(..)
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Mem(_)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Rc(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Param(_) => None,
        }
    }
    /// The regions a value of type `ty` names (`Ty::held_regions`), each with whether the value,
    /// or the one it borrows, owns it: only owned structs it holds name it (`Shape::homes`).
    pub(super) fn held_regions(&self, ty: &Ty) -> Vec<(String, bool)> {
        let mut named = Vec::new();
        ty.held_regions(&mut named);
        if named.is_empty() {
            return Vec::new();
        }
        let mut value = ty;
        while let Ty::Borrow(_, t, _) = value {
            value = t;
        }
        let shape = self.carrier_shape(value);
        (named.into_iter())
            .map(|r| {
                let own = shape.homes.contains(&r);
                (r, own)
            })
            .collect()
    }
    /// The fields of `s` that hold its home's owner (`syntax::owner_field`); none unless `s` is
    /// owned.
    pub(super) fn home_owner_fields<'s>(&self, s: &'s StructDecl) -> Vec<&'s Param> {
        if !self.owned(&s.name) {
            return Vec::new();
        }
        (s.fields.iter())
            .filter(|f| owner_field(&f.ty, |n| self.owned(n)))
            .collect()
    }
    pub fn struct_ty_args(&self, s: &str, home: &str, args: Vec<Ty>) -> Ty {
        Ty::Named(s.into(), self.homed(s).then(|| home.into()), args)
    }
}

/// The structs and enums whose fields name their home region (R-Home).
fn homed_types<'p>(decls: &Decls<'p>) -> NameSet<'p> {
    let has_home = mentions_home;
    let structs = (decls.structs())
        .filter(|(_, s)| s.fields.iter().any(|f| has_home(&f.ty)))
        .map(|(n, _)| n);
    let enums = (decls.enums())
        .filter(|(_, e)| (e.variants.iter().flat_map(|v| &v.fields)).any(|(t, _)| has_home(t)))
        .map(|(n, _)| n);
    structs.chain(enums).collect()
}

/// The homed structs (of `homed`) a field of which holds their home's owner, transitively
/// (`syntax::owner_field`; `syntax::Homes::owned` computes the same set before filling).
fn owned_types<'p>(decls: &Decls<'p>, homed: &NameSet<'p>) -> NameSet<'p> {
    let mut owned = NameSet::default();
    loop {
        let before = owned.len();
        for (n, s) in decls.structs() {
            if homed.contains(n)
                && s.fields
                    .iter()
                    .any(|f| owner_field(&f.ty, |m| owned.contains(m)))
            {
                owned.insert(n);
            }
        }
        if owned.len() == before {
            return owned;
        }
    }
}

impl<'p> Index<'p> {
    /// Which fields of generic `destruct` structs with drop glue the glue consumes, linear whatever
    /// the arguments (R-Kinds clauses 4–6): `destr` reads the declared field type linear with each
    /// type parameter `destruct`. Whether one field is depends on which others are, a consumed
    /// field adding nothing to its struct, and not monotonically, so the declarations decide it by
    /// the alternating fixpoint: from none, the fields linear with the `lower` bound consumed bound
    /// the consumed fields from above, the fields linear with those consumed bound them from below,
    /// and the bounds close in, one round per field at most, a `destr` walk per distinct field type
    /// each (the n² fields of n structs boxing one another have n types). A field below both is
    /// consumed (`Index::consumed`). One between them would be linear only if it is not consumed
    /// (decision 678's paradox); it is not (R-Kinds clause 6): the glue, which reads it linear
    /// with the lower bound consumed, must consume it, and every instance counts it. Decision
    /// 678's `D<L>` was one only while an instance with a linear argument could run the glue: none
    /// does (clause 5, decision 7327), and no program met since leaves a field between them.
    fn decide_consumed(&mut self) {
        let fields: Vec<(&'p str, usize, &'p Ty)> = (self.structs())
            .map(|(_, s)| s)
            .filter(|s| !s.tparams.is_empty() && s.drop.is_some() && s.destr == Destr::Destruct)
            .flat_map(|s| (s.fields.iter().enumerate()).map(|(i, f)| (s.name.as_str(), i, &f.ty)))
            .collect();
        let linear = |idx: &mut Index<'p>, assumed| -> crate::fxhash::FxSet<(&'p str, usize)> {
            idx.consumed = assumed;
            idx.forget_answers();
            let mut walked: crate::fxhash::FxMap<&'p Ty, bool> = Default::default();
            (fields.iter())
                .filter(|&&(.., t)| {
                    *walked
                        .entry(t)
                        .or_insert_with(|| idx.destr(t) == Destr::Linear)
                })
                .map(|&(n, i, _)| (n, i))
                .collect()
        };
        // The bounds close in because a walk keyed by instance reads fewer fields linear the
        // more are consumed. A program with an expansive cycle (W-Type) keys its walks by
        // declaration, so which instance of one a walk enters first decides what the others
        // add, and the bounds may swap for ever (decision 7328): past one round per field none
        // is consumed, which the glue checks and every instance read alike (the program is
        // rejected).
        let mut lower = crate::fxhash::FxSet::default();
        for _ in 0..=fields.len() {
            let upper = linear(self, lower.clone());
            let next = linear(self, upper.clone());
            if next == lower {
                self.consumed = lower;
                return;
            }
            lower = next;
        }
        self.consumed = Default::default();
    }
}

/// Strongly connected components of `edges`, each after every component it reaches
/// (Tarjan's algorithm, iterative).
pub(super) fn tarjan(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const NONE: usize = usize::MAX;
    let n = edges.len();
    let (mut index, mut low) = (vec![NONE; n], vec![0; n]);
    let mut on_stack = vec![false; n];
    let (mut stack, mut comps, mut next) = (Vec::new(), Vec::new(), 0);
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        // (node, next successor to visit): a node is numbered when its frame first runs.
        let mut calls = vec![(root, 0)];
        while let Some(&(v, i)) = calls.last() {
            if i == 0 {
                index[v] = next;
                low[v] = next;
                next += 1;
                stack.push(v);
                on_stack[v] = true;
            }
            if let Some(&w) = edges[v].get(i) {
                calls.last_mut().expect("tarjan frame").1 += 1;
                if index[w] == NONE {
                    calls.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            calls.pop();
            if let Some(&(u, _)) = calls.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                let mut comp = Vec::new();
                loop {
                    let w = stack.pop().expect("tarjan stack");
                    on_stack[w] = false;
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                comps.push(comp);
            }
        }
    }
    comps
}

/// Every `bound` item resolved, each after the items it names; one defined through itself
/// (which W-Name rejects) is left out, so a name of it stands for the unbounded bound.
fn bound_items<'p>(decls: &Decls<'p>) -> NameMap<'p, Bound> {
    let items = &decls.program().limits;
    let declared = |n: &str| items.iter().any(|b| b.name == n);
    let mut done: NameMap<'p, Bound> = NameMap::default();
    loop {
        let ready: Vec<&'p LimitItem> = (items.iter())
            .filter(|b| !done.contains_key(b.name.as_str()))
            .filter(|b| (b.expr.bound_names()).all(|n| done.contains_key(n) || !declared(n)))
            .collect();
        if ready.is_empty() {
            return done;
        }
        let resolved: Vec<(&'p str, Bound)> = (ready.into_iter())
            .map(|b| (b.name.as_str(), resolve_bound(&b.expr, &done, decls)))
            .collect();
        done.extend(resolved);
    }
}

/// `Index::resolve_bound` with the `bound` items resolved so far, `named`.
fn resolve_bound(e: &BoundExpr, named: &NameMap<'_, Bound>, env: &Decls<'_>) -> Bound {
    Bound::resolve(e, |n| named.get(n).cloned(), env)
}
