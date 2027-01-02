//! The type walks over declarations and their memo (`Answers`): destruction kinds, what a
//! value owns, the regions and storage it reaches, and what code handed it may write.

use super::*;
use std::sync::Arc;

/// A named type instance a type walk enters (`Index::seen_key`).
pub(in crate::check) type SeenKey<'a> = (&'a str, Option<&'a str>, &'a [Ty]);

/// What a type walk asks of each instance it enters, so one walk may ask two things of one
/// instance (`writes_variant_in` asks `holds_variant_in`) without mixing their answers up.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::check) enum Query {
    Destr,
    Owns,
    Regions,
    IsCopy,
    IsFix,
    Portable,
    CarriesBorrow,
    RepointsToPlace,
    RepointsToShape,
    RepointedUnnamed,
    ShapeBehindHandle,
    HasMutBorrow,
    InteriorMutBorrow,
    ExclusiveMut,
    OwnedMut,
    Parts,
    HoldsVariant,
    WritesVariant,
    MayWrite,
    MayWriteHeld,
    MayWriteFrozen,
    MayWriteUntold,
    HoldsParam,
    BorrowsBeside,
    HoldsElements,
    DropRow,
    Opaque,
    HoldsCode,
    Synchronised,
    Unplain,
    UnplainOrMut,
    /// `Unplain`, a raw pointer as what it points to (`cell_in`).
    Cell,
}

/// One type walk (`Index::walk`): the (query, type) pairs it has entered, finished or not.
///
/// Every query a walk asks (`Query`) joins what each (query, type) pair it reaches adds by
/// itself, below its fields: the boolean queries `or` (`is_copy` and `portable` join a part
/// that is not), `destr` takes the greatest, `owns` the union of its bits, the region, part,
/// and drop-row walks the union of what they collect (a drop row's glue in the order first
/// met), `opaque_part` the first part met. Each is monotone in its parts' answers, so at a
/// recursive type its answer is the least fixpoint: the join over every pair the type reaches.
/// A walk enters each pair once (`Seen::visit`), and meets it again, inside itself or after it
/// finished, as the join's empty answer: what it adds already reaches the walk's root through
/// the first entry. No answer of a pair is kept, so none still in progress is ever reused. A
/// walk costs one pass over the parts of each distinct pair it reaches however many paths reach
/// it (decision 7276); a walk by paths took a time exponential in the declarations of a cycle
/// (ten structs each borrowing the others, past 30 s), and in the depth of `P<P<…>>` with
/// `struct P<T> { a: T, b: T }` (decision 620). Only the walk's root answer is a type's: a
/// pair's answer is partial while a pair it reaches is in progress. What a walk adds at a type
/// rests on the type alone: a field's linearity whatever the arguments is read off the
/// declarations (`Index::consumed`), a homed instance's home is substituted into its fields
/// before they are walked (`Checker::drop_row_in`), and a callback's own regions renamed
/// (`Index::ref_regions_in`). An instance of a struct with drop glue is linear if an argument
/// is (`Index::named_destr`), asked in the same walk: an argument the walk entered before is
/// cut, and whatever linearity it has already reaches the root through its first entry.
pub(in crate::check) struct Walk {
    entered: RefCell<crate::fxhash::FxSet<(Query, u32)>>,
    /// Type ids, one per distinct type the walk meets.
    ids: RefCell<FxMap<Ty, u32>>,
    /// Whether keys are instances (`Index::seen_key`), else declarations.
    instances: bool,
}

impl Walk {
    /// The walk, at no type yet.
    pub(in crate::check) fn top(&self) -> Seen<'_> {
        Seen(self)
    }
    /// `t`'s id, one per distinct type: looked up by the type itself, which a hit neither
    /// clones nor erases.
    fn id(&self, t: &Ty) -> u32 {
        let mut ids = self.ids.borrow_mut();
        if let Some(&id) = ids.get(t) {
            return id;
        }
        let next = u32::try_from(ids.len()).expect("fewer than 2^32 types in one walk");
        ids.insert(t.clone(), next);
        next
    }
    /// Whether the walk enters the instance `ty`, which `key` names (`Index::seen_key`), for
    /// `query` for the first time: one entry per distinct instance, or per declaration in a
    /// program with an expansive cycle (W-Type), whose instances never repeat and whose keys
    /// `seen_key` erases.
    fn enter(&self, query: Query, ty: &Ty, (n, home, _): SeenKey<'_>) -> bool {
        let id = match self.instances {
            true => self.id(ty),
            false => self.id(&Ty::Named(n.into(), home.map(TyName::from), Vec::new())),
        };
        self.entered.borrow_mut().insert((query, id))
    }
}

/// Where a type walk is: the walk (`Walk`), which its parts are walked inside.
#[derive(Clone, Copy)]
pub(in crate::check) struct Seen<'a>(&'a Walk);

impl Seen<'_> {
    /// `f`'s answer of `query` at the instance `ty`, which `key` names, the first time the walk
    /// enters it for `query` (`Walk::enter`); `cut`, the join's empty answer, after.
    pub(in crate::check) fn visit<V>(
        self,
        query: Query,
        ty: &Ty,
        key: SeenKey<'_>,
        cut: V,
        f: impl FnOnce() -> V,
    ) -> V {
        if self.0.enter(query, ty, key) {
            f()
        } else {
            cut
        }
    }
}

/// A type walk's root answer (`Index::asked`).
enum Answer {
    Bool(bool),
    Owns(Owns),
    Destr(Destr),
    /// What the walk passed its `out`, in order (`Index::regions`).
    Storage(Vec<Storage>),
}

impl Answer {
    fn bool(&self) -> bool {
        match self {
            Answer::Bool(b) => *b,
            _ => unreachable!("a boolean query's answer"),
        }
    }
    fn owns(&self) -> Owns {
        match self {
            Answer::Owns(o) => *o,
            _ => unreachable!("an `owns` query's answer"),
        }
    }
    fn destr(&self) -> Destr {
        match self {
            Answer::Destr(d) => *d,
            _ => unreachable!("a `destr` query's answer"),
        }
    }
}

/// The type walk answers kept per index (`Index::asked`) and each type's drop glue
/// (`Index::glue_of`). An answer is kept by its query, the entry point's own parameters
/// (`Index::regions`' flags, `repoints_to_place`'s `shape`) and the type it was asked of, kept
/// once and named by its number (`tys`): a query clones nothing, and a miss clones a type only
/// the first time any query asks of it. Only answers asked with no type parameter in scope are
/// kept (`asked`).
#[derive(Default)]
pub(super) struct Answers {
    tys: crate::fxhash::FxMap<Ty, u32>,
    kept: crate::fxhash::FxMap<(Query, u8, u32), Answer>,
    glues: crate::fxhash::FxMap<u32, Arc<GlueOf>>,
    /// `may_borrow_into_shape`'s answers by the numbers of the result and the storage type,
    /// each with the closed type parameters it was asked under.
    shapes: crate::fxhash::FxMap<(u32, u32), Vec<ShapeAnswer>>,
    /// `Index::borrows_into`'s answers by the numbers of the holder and the storage type and
    /// whether only a write's borrows count.
    borrows: crate::fxhash::FxMap<(u32, u32, bool), bool>,
    /// The types a type stores (`Index::parts_in`), and with whether only a write's borrows
    /// count, those the borrows among them reach (`Index::pointees`); `None` at an opaque part.
    parts: crate::fxhash::FxMap<u32, Option<Arc<[Ty]>>>,
    pointees: crate::fxhash::FxMap<(u32, bool), Option<Arc<[Ty]>>>,
    /// `Checker::borrow_positions`' lists, by the number of the type.
    positions: crate::fxhash::FxMap<u32, Arc<[Ty]>>,
    /// `Index::plain`, by the number of the type.
    plain: crate::fxhash::FxMap<u32, bool>,
    /// `Checker::holder_positions`, by the number of the type.
    holders: crate::fxhash::FxMap<u32, Arc<holders::Positions>>,
    /// The walks `asked` made to keep an answer, for the tests that pin what is kept.
    #[cfg(test)]
    walked: usize,
}

impl Answers {
    /// The number of `ty`, kept first.
    fn ty_id(&mut self, ty: &Ty) -> u32 {
        if let Some(&i) = self.tys.get(ty) {
            return i;
        }
        let i = u32::try_from(self.tys.len()).expect("fewer than 2^32 types");
        self.tys.insert(ty.clone(), i);
        i
    }
    /// Drops every kept walk answer (`Index::forget_answers`); the type numbers and the drop
    /// glue stay.
    fn forget(&mut self) {
        self.kept.clear();
        self.shapes.clear();
        self.borrows.clear();
        self.parts.clear();
        self.pointees.clear();
        self.positions.clear();
        self.holders.clear();
        self.plain.clear();
    }
    /// The drop glue kept for `ty` (`Index::glue_of`).
    fn glue(&self, ty: &Ty) -> Option<&Arc<GlueOf>> {
        self.tys.get(ty).and_then(|t| self.glues.get(t))
    }
    /// Keeps `g` as `ty`'s drop glue.
    fn keep_glue(&mut self, ty: &Ty, g: Arc<GlueOf>) {
        let t = self.ty_id(ty);
        self.glues.insert(t, g);
    }
    /// The answer kept for `query` with `flags` at `ty`, else the number of `ty` if it has one,
    /// which `keep` takes.
    fn kept(&self, (query, flags): (Query, u8), ty: &Ty) -> Result<&Answer, Option<u32>> {
        let t = self.tys.get(ty).copied();
        if let Some(answer) = t.and_then(|t| self.kept.get(&(query, flags, t))) {
            return Ok(answer);
        }
        Err(t)
    }
    /// Keeps `answer` for `query` with `flags` at `ty`, whose number `kept` found (`t`).
    fn keep(&mut self, (query, flags): (Query, u8), ty: &Ty, t: Option<u32>, answer: Answer) {
        let t = t.unwrap_or_else(|| self.ty_id(ty));
        self.kept.insert((query, flags, t), answer);
        #[cfg(test)]
        {
            self.walked += 1;
        }
    }
    /// `Index::may_borrow_into_shape`'s answer kept for `result` and `storage` under `closed`.
    fn shape(&self, result: &Ty, storage: &Ty, closed: &[&str]) -> Option<bool> {
        let (r, s) = (self.tys.get(result)?, self.tys.get(storage)?);
        let kept = self.shapes.get(&(*r, *s))?;
        let same = |c: &[Box<str>]| {
            c.len() == closed.len() && c.iter().zip(closed).all(|(a, b)| **a == **b)
        };
        kept.iter().find(|(c, _)| same(c)).map(|&(_, b)| b)
    }
    /// Keeps `b` as `may_borrow_into_shape`'s answer for `result` and `storage` under `closed`.
    fn keep_shape(&mut self, result: &Ty, storage: &Ty, closed: &[&str], b: bool) {
        let key = (self.ty_id(result), self.ty_id(storage));
        let closed = closed.iter().map(|&c| c.into()).collect();
        self.shapes.entry(key).or_default().push((closed, b));
    }
}

/// A `may_borrow_into_shape` answer and the closed type parameters it was asked under.
type ShapeAnswer = (Box<[Box<str>]>, bool);

/// Whether `t` names a struct or enum, at any depth: whether a walk of it may pass
/// declarations, and so is worth keeping (`Index::asked`).
fn names_decl(t: &Ty) -> bool {
    matches!(t, Ty::Named(..)) || t.args().any(|(_, a)| names_decl(a))
}

/// Whether `Index::asked` keeps the answer of a walk of `ty` under `tps` (its doc says why not
/// under type parameters): the one test, so a walk that skips `asked` skips it for `asked`'s reason.
fn kept_at(ty: &Ty, tps: TParams<'_>) -> bool {
    tps.list.is_empty() && names_decl(ty)
}

/// The drop glue destroying a value of a type may run (`Index::glue_of`): the structs whose
/// glue it runs, by name, and the type parameters it holds so.
pub(in crate::check) type GlueOf = (Vec<String>, Vec<String>);

/// A named type's arguments; none for any other type.
fn ty_args(ty: &Ty) -> &[Ty] {
    match ty {
        Ty::Named(_, _, args) => args,
        _ => &[],
    }
}

/// The name `Index::ref_regions_in` gives the regions a callback's signature binds: no region
/// name contains a space, so no program names it.
const FN_BOUND: &str = "fn bound";

/// What completes a position's storage in `Index::unnamed` (a field binder's reflected type's).
type Expand<'a> = &'a dyn Fn(&mut BTreeSet<Storage>);

/// Which raw region types and owners a region walk (`Index::regions`) counts as reaching
/// their region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Raw {
    /// None: only a `Ref`, `Rc` or `Gen` handle (`Index::handle_storage`).
    No,
    /// `All`'s, and a region owner, through whose shared borrow code allocates (`alloc_ref`,
    /// `gen_new`), writing the region's allocator: what copies of a value may write through
    /// together (R-TypeBound clause 8).
    Writers,
    /// `Ptr` and `Mem`: every handle a holder reads region storage through.
    All,
    /// None, nor an `Rc` or `Arc`: the `Ref` and `Gen` handles every copy of a value reaches
    /// alike, through which code writes region storage plainly (`Index::value_handles`). An
    /// `Rc` is no portable value, and an `Arc`'s payload is written only through its cells.
    Copies,
}

impl Raw {
    /// Whether `handle`, a region handle or owner, reaches its region for this question.
    fn counts(self, handle: &Ty) -> bool {
        match self {
            Raw::No => matches!(handle, Ty::RRef(..) | Ty::Gen(..) | Ty::Rc(..)),
            Raw::Copies => matches!(handle, Ty::RRef(..) | Ty::Gen(..)),
            Raw::Writers => matches!(handle, region_handle_ty!()),
            Raw::All => !matches!(handle, Ty::Owner(..)),
        }
    }
}

/// Whether `a` and `b` may be one type: equal up to regions and declared origins, an abstract
/// or erroneous type matching any (`Index::may_borrow_into`), but a type parameter among
/// `closed` (R-ShapeStable clause 12) matching only itself or a type parameter not among them.
/// An `&mut T` is no `&T` wherever it lies: W-Type converts neither to the other.
fn may_same(a: &Ty, b: &Ty, closed: &[&str]) -> bool {
    let is_closed = |t: &Ty| matches!(t, Ty::Param(p) if closed.contains(&p.as_str()));
    match (a, b) {
        (Ty::Answer(_) | Ty::Error, _) | (_, Ty::Answer(_) | Ty::Error) => true,
        (Ty::Param(x), Ty::Param(y)) => x == y || !is_closed(a) || !is_closed(b),
        _ if is_closed(a) || is_closed(b) => false,
        (Ty::Param(_), _) | (_, Ty::Param(_)) => true,
        (Ty::Named(n, _, x), Ty::Named(m, _, y)) => {
            n == m && x.len() == y.len() && x.iter().zip(y).all(|(s, t)| may_same(s, t, closed))
        }
        (Ty::Borrow(m, s, _), Ty::Borrow(n, t, _)) => m == n && may_same(s, t, closed),
        (Ty::Boxed(_, s), Ty::Boxed(_, t))
        | (Ty::RRef(_, s), Ty::RRef(_, t))
        | (Ty::Ptr(_, s), Ty::Ptr(_, t))
        | (Ty::Slice(s), Ty::Slice(t))
        | (Ty::Gen(_, s), Ty::Gen(_, t))
        | (Ty::Atomic(s), Ty::Atomic(t))
        | (Ty::Mutex(s), Ty::Mutex(t))
        | (Ty::Cont(s, _), Ty::Cont(t, _))
        | (Ty::Queue(s, _), Ty::Queue(t, _))
        | (Ty::Slots(s, _), Ty::Slots(t, _)) => may_same(s, t, closed),
        (Ty::Rc(c, _, s), Ty::Rc(d, _, t)) => c == d && may_same(s, t, closed),
        (Ty::Fixed(s), Ty::Fixed(t)) => s == t,
        // A view lends an array's elements (`array_view_mut`): a `Slice` of `T` may point into
        // an `Array` of `T` (decision 6721), a byte view into a byte array among them.
        (Ty::Slice(s), Ty::Array(_, t)) | (Ty::Array(_, t), Ty::Slice(s)) => may_same(s, t, closed),
        (Ty::Array(_, s), Ty::Array(_, t)) => may_same(s, t, closed),
        (Ty::Float(s), Ty::Float(t)) => s == t,
        _ => std::mem::discriminant(a) == std::mem::discriminant(b),
    }
}

impl<'p> Index<'p> {
    /// Drops every kept type walk answer (`asked`): a fact walks read changed. The types and
    /// lists they were kept by stay, and the drop glue, which reads none of those facts.
    pub(super) fn forget_answers(&mut self) {
        self.answers.get_mut().expect("walk memo").forget();
    }
    /// The drop glue destroying a value of `ty` may run, by declaration (its struct's name,
    /// `drop_unit`'s): that of each struct
    /// it holds by value, through an owning pointer (a box, an `Rc`, a `Mutex`, a tracked or
    /// pool owner's list) or as a type argument, whose glue may destroy its values from raw
    /// storage; and the type parameters
    /// of `ty` itself it holds so, whose values are the instantiating code's (R-NoAmbient), a
    /// parameter behind a type argument's raw storage among them (`Buf<T>`'s elements).
    /// Kept per type (`Answers::glues`): a destruction asks it of its type at every destroy,
    /// and each walk passes every declaration the type reaches.
    pub(in crate::check) fn glue_of(&self, ty: &Ty) -> Arc<GlueOf> {
        if let Some(g) = self.answers.read().expect("walk memo").glue(ty) {
            return Arc::clone(g);
        }
        let g = Arc::new(self.glue_walk(ty));
        (self.answers.write().expect("walk memo")).keep_glue(ty, Arc::clone(&g));
        g
    }
    /// `glue_of`'s walk.
    fn glue_walk(&self, ty: &Ty) -> GlueOf {
        let (mut out, mut params) = (Vec::new(), Vec::new());
        let mut seen: crate::fxhash::FxSet<&str> = Default::default();
        // Each type with whether it comes from a declaration's fields, whose type parameters
        // are the declaration's, not `ty`'s.
        let mut work = vec![(ty, false)];
        while let Some((t, decl)) = work.pop() {
            match t {
                Ty::Named(n, _, args) => {
                    // A struct with no glue whose fields hold no type parameter by value owns
                    // nothing of its arguments: an iterator borrowing `T`s (`BufIter<T>`).
                    let borrows_args = self.struct_decl(n).is_some_and(|s| {
                        s.drop.is_none() && (s.fields.iter()).all(|f| !holds_by_value(&f.ty))
                    });
                    if !borrows_args {
                        work.extend(args.iter().map(|a| (a, decl)));
                    }
                    if !seen.insert(n) {
                        continue;
                    }
                    if let Some(s) = self.struct_decl(n) {
                        if s.drop.is_some() {
                            out.push(s.name.clone());
                        }
                        work.extend(s.fields.iter().map(|f| (&f.ty, true)));
                    } else if let Some(e) = self.enum_decl(n) {
                        let fields = e.variants.iter().flat_map(|v| &v.fields);
                        work.extend(fields.map(|(t, _)| (t, true)));
                    }
                }
                Ty::Boxed(_, t) | Ty::Rc(_, _, t) | Ty::Mutex(t) | Ty::Array(_, t) => {
                    work.push((t, decl))
                }
                Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) => {
                    work.extend(ts.iter().map(|t| (t, decl)))
                }
                Ty::Param(n) if !decl => params.push(n.clone()),
                scalar_ty!()
                | Ty::Borrow(..)
                | Ty::RRef(..)
                | Ty::Ptr(..)
                | Ty::Mem(_)
                | Ty::Slice(..)
                | Ty::Gen(..)
                | Ty::Cont(..)
                | Ty::Queue(..)
                | Ty::Atomic(_)
                | Ty::Slots(..)
                | Ty::Owner(RegionClass::Arena, ..)
                | Ty::Fn(_)
                | Ty::Dyn(..)
                | Ty::Param(_) => {}
            }
        }
        (out, params)
    }
    pub fn destr(&self, ty: &Ty) -> Destr {
        self.destr_with(ty, TParams::NONE)
    }
    pub fn destr_with(&self, ty: &Ty, tps: TParams<'_>) -> Destr {
        let walk = || Answer::Destr(self.destr_in(ty, tps, self.walk().top()));
        self.asked((Query::Destr, 0), ty, tps, walk, Answer::destr)
    }
    fn destr_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> Destr {
        match ty {
            Ty::Param(n) => tp_lookup(tps, n).map_or(Destr::Destruct, tp_destr),
            Ty::Named(n, _, args) => {
                let key = self.seen_key(n, None, args);
                seen.visit(Query::Destr, ty, key, Destr::Forget, || {
                    self.named_destr(ty, tps, seen)
                })
            }
            // An array is as `forget`, `destruct` or linear as its element (R-Array).
            Ty::Boxed(_, t) | Ty::Mutex(t) | Ty::Array(_, t) => self.destr_in(t, tps, seen),
            // `Rc[r] T` and `Arc[r] T` are affine and destructed at their last count (decision
            // 399): `destruct` at least.
            Ty::Rc(_, _, t) => self.destr_in(t, tps, seen).max(Destr::Destruct),
            Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::NewQueue
            | Ty::Slots(..)
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_) => Destr::Linear,
            Ty::Owner(RegionClass::Tracked | RegionClass::Pool, ..) => Destr::Destruct,
            Ty::Answer(k) => k.destr,
            plain_ty!()
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Atomic(_)
            | Ty::Owner(RegionClass::Arena, ..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => Destr::Forget,
        }
    }
    /// `destr` of the struct or enum instance `ty`, which the walk entered.
    fn named_destr(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> Destr {
        let Ty::Named(n, _, args) = ty else {
            return Destr::Forget;
        };
        if let Some(s) = self.struct_decl(n) {
            let mut d = s.destr;
            if !s.tparams.is_empty() {
                // The glue is checked with each type parameter at most `destruct` (R-Kinds
                // clause 5): it never runs on an instance with a linear type argument, which is
                // linear whatever its fields, the ones the glue consumes included (decision 7327).
                if s.drop.is_some()
                    && args
                        .iter()
                        .any(|a| self.destr_in(a, tps, seen) == Destr::Linear)
                {
                    return Destr::Linear;
                }
                let inst = Instance::new(&s.tparams, args);
                for (i, f) in s.fields.iter().enumerate() {
                    // Drop glue consumes a field linear whatever the arguments (R-Kinds clause
                    // 4): it adds nothing to a `destruct` struct.
                    if self.consumed.contains(&(s.name.as_str(), i)) {
                        continue;
                    }
                    // A raw-holding struct owns the values in its own storage (`Ptr[home] T`,
                    // R-Kinds clause 5).
                    let t = match inst.field(&f.ty) {
                        Cow::Borrowed(Ty::Ptr(r, t)) if r == HOME => Cow::Borrowed(&**t),
                        Cow::Owned(Ty::Ptr(r, t)) if r == HOME => Cow::Owned(*t),
                        t => t,
                    };
                    d = d.max(self.destr_in(&t, tps, seen));
                }
            }
            d
        } else if let Some(e) = self.enum_decl(n) {
            let mut d = e.destr;
            if !e.tparams.is_empty() {
                let inst = Instance::new(&e.tparams, args);
                for (ft, _) in e.variants.iter().flat_map(|v| &v.fields) {
                    d = d.max(self.destr_in(&inst.field(ft), tps, seen));
                }
            }
            d
        } else {
            Destr::Forget
        }
    }
    pub fn is_linear_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.destr_with(ty, tps) == Destr::Linear
    }
    /// R-NeedsDrop: some drop glue other than storage reclaim exists, transitively.
    pub fn needs_drop(&self, ty: &Ty) -> bool {
        self.needs_drop_with(ty, TParams::NONE)
    }
    pub fn needs_drop_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.owns(ty, tps).any(Owns::NEEDS_DROP)
    }
    /// Core W writes every destruction that does something, storage reclaim included: a value
    /// that owns anything (W-ExplicitDrop clause 1).
    pub fn must_destroy_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        !self.owns(ty, tps).is_empty()
    }
    /// Whether destroying a value of this type runs glue, frees a box or an `Rc` cell, or
    /// releases a tracked or pool owner: what native code calls at a destroy,
    /// besides an arena owner's release, which owns nothing here.
    pub(crate) fn destroy_calls(&self, ty: &Ty) -> bool {
        self.owns(ty, TParams::NONE).any(Owns::CALLS)
    }
    /// A value of this type owns continuations it may hold: consuming it otherwise than by
    /// `resume`/`cancel`/`drop_empty` or its drop glue abandons them (R-Linear), and it has an
    /// owner (R-ContCapture).
    pub(in crate::check) fn owns_cont(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.owns(ty, tps).any(Owns::CONTS)
    }
    /// A value of this type holds a tracked or pool region owner by value, whose release a leak
    /// would skip with everything it stores (R-RegionRef clause 10).
    pub(in crate::check) fn owns_owner(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.owns(ty, tps).any(Owns::OWNERS)
    }
    /// What `discard` of a value of this type gives up without running anything (R-Linear
    /// clause 5): what it owns below a struct or enum itself, whose own glue is R-Kinds' (a
    /// linear type runs none), or what any other type owns.
    pub(in crate::check) fn discard_loses(&self, ty: &Ty, tps: TParams<'_>) -> Owns {
        match ty {
            Ty::Mutex(t) | Ty::Array(_, t) => self.discard_loses(t, tps),
            Ty::Named(..) => {
                let walk = || Answer::Owns(self.named_owns(ty, tps, self.walk().top(), false));
                self.asked((Query::Owns, 1), ty, tps, walk, Answer::owns)
            }
            _ => self.owns(ty, tps),
        }
    }
    /// What a value of this type owns that its destruction must reach (W-ExplicitDrop clause
    /// 1), by value through fields, variant payloads and the payloads of boxes, cells and
    /// mutexes, transitively, each instance once (`seen_key`).
    pub(in crate::check) fn owns(&self, ty: &Ty, tps: TParams<'_>) -> Owns {
        let walk = || Answer::Owns(self.owns_in(ty, tps, self.walk().top()));
        self.asked((Query::Owns, 0), ty, tps, walk, Answer::owns)
    }
    fn owns_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> Owns {
        match ty {
            Ty::Param(n) => match tp_lookup(tps, n) {
                Some(tp) => {
                    Owns::MAY_DROP.when(tp_destr(tp) != Destr::Forget)
                        | Owns::MAY_BOX.when(!tp.bound.copy)
                }
                None => Owns::MAY_DROP | Owns::MAY_BOX,
            },
            Ty::Answer(k) => Owns::MAY_DROP.when(k.destr != Destr::Forget),
            Ty::Named(..) => self.named_owns(ty, tps, seen, true),
            Ty::Boxed(_, t) => Owns::BOX | self.owns_in(t, tps, seen),
            // The cell's `free⟨r⟩` runs at its last destroy whatever the payload (R-NeedsDrop).
            Ty::Rc(_, _, t) => Owns::RC | self.owns_in(t, tps, seen),
            Ty::Mutex(t) | Ty::Array(_, t) => self.owns_in(t, tps, seen),
            Ty::Dyn(..) => Owns::BOX,
            Ty::Cont(..) | Ty::Queue(..) | Ty::NewQueue | Ty::Slots(..) | Ty::NewSlots => {
                Owns::CONT
            }
            Ty::Fd => Owns::FD,
            // A group is plain data: its tasks are its table's (R-Device clause 15).
            Ty::Group => Owns::NONE,
            Ty::Mem(_) => Owns::MEM,
            Ty::Owner(RegionClass::Tracked | RegionClass::Pool, ..) => Owns::OWNER,
            plain_ty!()
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Atomic(_)
            | Ty::Owner(RegionClass::Arena, ..)
            | Ty::Fn(_) => Owns::NONE,
        }
    }
    /// What the struct or enum `ty` names owns: through its fields or variant payloads, `seen`
    /// cutting recursion through it, and with `own` its own glue and linearity.
    fn named_owns(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>, own: bool) -> Owns {
        let Ty::Named(n, ..) = ty else {
            return Owns::NONE;
        };
        if let Some(s) = self.struct_decl(n) {
            let mine =
                Owns::LINEAR.when(s.destr == Destr::Linear) | Owns::GLUE.when(s.drop.is_some());
            let fields = s.fields.iter().map(|f| &f.ty);
            mine.when(own) | self.fields_own(ty, (&s.name, &s.tparams), fields, tps, seen)
        } else if let Some(e) = self.enum_decl(n) {
            let payloads = e.variants.iter().flat_map(|v| &v.fields).map(|(t, _)| t);
            let mine = Owns::LINEAR.when(e.destr == Destr::Linear);
            mine.when(own) | self.fields_own(ty, (&e.name, &e.tparams), payloads, tps, seen)
        } else {
            Owns::NONE
        }
    }
    fn fields_own<'t>(
        &self,
        ty: &Ty,
        (name, tparams): (&str, &[TypeParam]),
        fields: impl Iterator<Item = &'t Ty>,
        tps: TParams<'_>,
        seen: Seen<'_>,
    ) -> Owns {
        let args = ty_args(ty);
        let key = self.seen_key(name, None, args);
        seen.visit(Query::Owns, ty, key, Owns::NONE, || {
            let inst = Instance::new(tparams, args);
            fields.fold(Owns::NONE, |o, t| {
                o | self.owns_in(&inst.field(t), tps, seen)
            })
        })
    }
    /// Regions a holder of this type may read through a `Ref[r]` (`get⟨r⟩`), through owned
    /// structure and borrows.
    pub(in crate::check) fn ref_regions(&self, ty: &Ty, out: &mut BTreeSet<String>) {
        // Without type parameters to look through, every storage found is a region's; a type
        // names no allocator (`ref_regions_in` yields none).
        let mut add = |s: Storage| match s {
            Storage::Region(r) => {
                out.insert(r);
            }
            Storage::Allocator(_) | Storage::Param(_) => {}
        };
        self.regions(ty, (None, Raw::All, false, false), &mut add);
    }
    /// Whether copies of a value of this type share a writer of region storage (R-TypeBound
    /// clause 8): a `Ref`, `Rc` or `Gen` handle, a raw `Ptr` or `Mem`, or a region owner
    /// (`Raw::Writers`). A view is no writer: its slots are its origins' (decision 12581).
    pub(in crate::check) fn copies_share_writer(&self, ty: &Ty) -> bool {
        // With no type parameters to look through, the walk finds only regions.
        let mut any = false;
        self.regions(ty, (None, Raw::Writers, false, false), &mut |_| any = true);
        any
    }
    /// `ref_regions`, but an `unsafe portable` struct's own fields are its assertion's (U3,
    /// systems.md §3.2): only its type arguments are walked. The handles a handler field of this
    /// type holds, through which a clause may write region storage without a plain write to
    /// the field (R-SharedState clause 4): a `Buf`'s allocation is reached only through the
    /// `Buf`, whose writes are plain or behind its `Mutex`.
    pub(in crate::check) fn state_handles(&self, ty: &Ty) -> bool {
        let mut any = false;
        let mut add = |s: Storage| any |= matches!(s, Storage::Region(_));
        self.regions(ty, (None, Raw::All, false, true), &mut add);
        any
    }
    /// `ref_regions`, and the storage behind each type parameter the type mentions that `tps`
    /// does not bound `copy`: a value of type `T` may hold handles into the regions `T` is
    /// instantiated with, which code checked under `tps` cannot name (R-Spawn clause 12).
    pub(in crate::check) fn storage_regions(
        &self,
        ty: &Ty,
        tps: TParams<'_>,
        out: &mut BTreeSet<Storage>,
    ) {
        let mut add = |s| {
            out.insert(s);
        };
        self.regions(ty, (Some(tps), Raw::All, false, false), &mut add);
    }
    /// `storage_regions`, and what a callback's signature names: the storage a parameter of
    /// type `ty` names (R-Spawn clause 15), which code handed a callback reaches through what
    /// it passes and what the callback returns.
    pub(in crate::check) fn named_storage(
        &self,
        ty: &Ty,
        tps: TParams<'_>,
        out: &mut BTreeSet<Storage>,
    ) {
        let mut add = |s| {
            out.insert(s);
        };
        self.regions(ty, (Some(tps), Raw::All, true, false), &mut add);
    }
    /// `named_storage` through `Ref`, `Rc` and `Gen` handles only: the region storage code
    /// handed a value of type `ty` may write by its declared type (R-Spawn clause 22). No
    /// builtin writes region storage through a raw `Ptr` or `Mem`, nor through a view.
    pub(in crate::check) fn handle_storage(
        &self,
        ty: &Ty,
        tps: TParams<'_>,
        out: &mut BTreeSet<Storage>,
    ) {
        let mut add = |s| {
            out.insert(s);
        };
        self.regions(ty, (Some(tps), Raw::No, true, false), &mut add);
    }
    /// `named_storage`, and an owner's region (`Raw::Writers`): the storage a position of type
    /// `ty` shows the code given it (R-Spawn clause 15). An owner's region is storage its
    /// holder allocates in and reaches through the handles it hands out, so it is shown, not
    /// hidden behind a borrow.
    pub(in crate::check) fn position_storage(
        &self,
        ty: &Ty,
        tps: TParams<'_>,
        out: &mut BTreeSet<Storage>,
    ) {
        let mut add = |s| {
            out.insert(s);
        };
        self.regions(ty, (Some(tps), Raw::Writers, true, false), &mut add);
    }
    /// The positions of a parameter of declared type `ty`, under its unit's `tps`, that do not
    /// name the storage `w` its code writes (R-Spawn clause 15): each outermost part whose own
    /// type's `position_storage`, as `expand` completes them, lack `w`, with its type and that
    /// storage. A position naming `w` is `w`'s own; its parts are judged at their own positions.
    /// A callback is never descended: it hands what its signature names other than `w` (what
    /// its result brings back, what its parameters' callbacks are given), wherever it sits.
    pub(in crate::check) fn unnamed(
        &self,
        ty: &Ty,
        tps: TParams<'_>,
        w: &Storage,
        expand: Expand<'_>,
        out: &mut Vec<(Ty, BTreeSet<Storage>)>,
    ) {
        self.unnamed_in(ty, (tps, expand), w, out, &mut Vec::new());
    }
    fn unnamed_in(
        &self,
        ty: &Ty,
        how: (TParams<'_>, Expand<'_>),
        w: &Storage,
        out: &mut Vec<(Ty, BTreeSet<Storage>)>,
        seen: &mut Vec<Ty>,
    ) {
        let (tps, expand) = how;
        let mut named = BTreeSet::new();
        self.position_storage(ty, tps, &mut named);
        expand(&mut named);
        if !named.contains(w) {
            out.push((ty.clone(), named));
            return;
        }
        match ty {
            Ty::Fn(_) => {
                named.remove(w);
                out.push((ty.clone(), named));
            }
            Ty::RRef(_, t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Boxed(_, t)
            | Ty::Borrow(_, t, _)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.unnamed_in(t, how, w, out, seen),
            Ty::Named(n, home, args) => {
                let key = self.once(ty);
                if seen.contains(&key) {
                    return;
                }
                seen.push(key);
                let (tparams, fields): (&[TypeParam], Vec<&Ty>) =
                    if let Some(s) = self.struct_decl(n) {
                        (&s.tparams, s.fields.iter().map(|f| &f.ty).collect())
                    } else if let Some(e) = self.enum_decl(n) {
                        let payloads = e.variants.iter().flat_map(|v| &v.fields);
                        (&e.tparams, payloads.map(|(t, _)| t).collect())
                    } else {
                        return;
                    };
                let inst = Instance::new(tparams, args);
                for t in fields {
                    let t = inst.field(t);
                    match home {
                        Some(h) => self.unnamed_in(&t.subst_region(HOME, h), how, w, out, seen),
                        None => self.unnamed_in(&t, how, w, out, seen),
                    }
                }
            }
            scalar_ty!()
            | Ty::Param(_)
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Dyn(..) => {}
        }
    }
    /// The regions a value of type `ty` reaches through the `Ref` and `Gen` handles it holds
    /// (`Raw::Copies`), whatever type parameters it names.
    pub(in crate::check) fn value_handles(&self, ty: &Ty, out: &mut BTreeSet<String>) {
        let mut add = |s: Storage| {
            if let Storage::Region(r) = s {
                out.insert(r);
            }
        };
        self.regions(ty, (None, Raw::Copies, false, false), &mut add);
    }
    /// `ref_regions_in` from the root `ty`, what it finds kept per root (`asked`).
    fn regions(
        &self,
        ty: &Ty,
        how: (Option<TParams<'_>>, Raw, bool, bool),
        out: &mut dyn FnMut(Storage),
    ) {
        // `asked` would walk too, into a `Vec` it then drops.
        if !kept_at(ty, how.0.unwrap_or(TParams::NONE)) {
            return self.ref_regions_in(ty, how, out, self.walk().top());
        }
        let (tps, raw, sig, u3) = how;
        // Positional digits, not `|` of shifted bits: over disjoint bits `|` and `^` are one
        // function. Base 4, the most values one of them takes (`Raw`).
        let flags = [
            u8::from(tps.is_some()),
            raw as u8,
            u8::from(sig),
            u8::from(u3),
        ]
        .iter()
        .fold(0u8, |f, &d| f * 4 + d);
        let walk = || {
            let mut found = Vec::new();
            self.ref_regions_in(ty, how, &mut |s| found.push(s), self.walk().top());
            Answer::Storage(found)
        };
        let replay = |a: &Answer| match a {
            Answer::Storage(found) => found.iter().for_each(|s| out(s.clone())),
            _ => unreachable!("a region query's answer"),
        };
        let tps = tps.unwrap_or(TParams::NONE);
        self.asked((Query::Regions, flags), ty, tps, walk, replay)
    }
    /// `raw`: which of `Ptr` and `Mem` count as reaching their region (`Raw`); `sig`:
    /// whether a callback's signature does; `u3`: whether an `unsafe portable` struct stands
    /// for its fields (`state_handles`).
    fn ref_regions_in(
        &self,
        ty: &Ty,
        (tps, raw, sig, u3): (Option<TParams<'_>>, Raw, bool, bool),
        out: &mut dyn FnMut(Storage),
        seen: Seen<'_>,
    ) {
        let how = (tps, raw, sig, u3);
        match ty {
            Ty::Param(n)
                if tps.is_some_and(|t| !tp_lookup(t, n).is_some_and(|tp| tp.bound.copy)) =>
            {
                out(Storage::Param(n.clone()));
            }
            Ty::RRef(r, t) | Ty::Gen(r, t) | Ty::Rc(_, r, t) => {
                if raw.counts(ty) {
                    out(Storage::Region(r.clone()));
                }
                self.ref_regions_in(t, how, out, seen);
            }
            Ty::Ptr(r, t) => {
                if raw.counts(ty) {
                    out(Storage::Region(r.clone()));
                }
                self.ref_regions_in(t, how, out, seen);
            }
            Ty::Mem(r) if raw.counts(ty) => out(Storage::Region(r.clone())),
            // An unbranded owner's region has no name: any one stands for it.
            Ty::Owner(_, r, _) if raw.counts(ty) => {
                out(Storage::Region(r.clone().unwrap_or_else(|| "_".into())))
            }
            // A view names no region: where its slots live is its origins' (decision 12554),
            // and only its elements' own regions are the type's.
            Ty::Boxed(_, t)
            | Ty::Borrow(_, t, _)
            | Ty::Mutex(t)
            | Ty::Array(_, t)
            | Ty::Slice(t) => self.ref_regions_in(t, how, out, seen),
            // Not the regions a callback binds itself. They are renamed to one no program
            // names, which is dropped: a type below names it where it names them, so the walk
            // enters a type for what the type names, wherever it meets it (`Seen::visit`).
            Ty::Fn(f) if sig => {
                let mut free = |s: Storage| {
                    if !matches!(&s, Storage::Region(r) if r == FN_BOUND) {
                        out(s);
                    }
                };
                let bound = |r: &str| match f.rparams.iter().any(|p| p == r) {
                    true => FN_BOUND.to_string(),
                    false => r.to_string(),
                };
                for t in f.params.iter().chain([&f.ret]) {
                    let t = match f.rparams.is_empty() {
                        true => Cow::Borrowed(t),
                        false => Cow::Owned(t.map_regions(&bound)),
                    };
                    self.ref_regions_in(&t, how, &mut free, seen);
                }
            }
            Ty::Named(n, home, args) => {
                if u3
                    && self
                        .struct_decl(n)
                        .is_some_and(|s| s.unsafe_portable.is_some())
                {
                    for a in args {
                        self.ref_regions_in(a, how, out, seen);
                    }
                    return;
                }
                let key = self.seen_key(n, home.as_deref(), args);
                seen.visit(Query::Regions, ty, key, (), || {
                    let mut visit = |inst: &Instance<'_>, t: &Ty| {
                        let t = inst.field(t);
                        match home {
                            Some(h) => {
                                self.ref_regions_in(&t.subst_region(HOME, h), how, out, seen)
                            }
                            None => self.ref_regions_in(&t, how, out, seen),
                        }
                    };
                    if let Some(s) = self.struct_decl(n) {
                        let inst = Instance::new(&s.tparams, args);
                        for f in &s.fields {
                            visit(&inst, &f.ty);
                        }
                    } else if let Some(e) = self.enum_decl(n) {
                        let inst = Instance::new(&e.tparams, args);
                        for (ty, _) in e.variants.iter().flat_map(|v| &v.fields) {
                            visit(&inst, ty);
                        }
                    }
                })
            }
            scalar_ty!()
            | Ty::Param(_)
            | Ty::Mem(_)
            | Ty::Fn(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Dyn(..) => {}
        }
    }
    /// Values of these types are copied, not moved.
    pub fn is_copy_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.asked_bool(Query::IsCopy, ty, tps, Self::is_copy_in)
    }
    fn is_copy_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Param(n) => tp_lookup(tps, n).is_some_and(|tp| tp.bound.copy),
            plain_ty!() => true,
            Ty::Borrow(..) | Ty::RRef(..) | Ty::Ptr(..) | Ty::Gen(..) | Ty::Fn(..) => true,
            Ty::Array(_, t) => self.is_copy_in(t, tps, seen),
            Ty::Named(n, ..) => {
                if let Some(s) = self.struct_decl(n) {
                    s.copy
                        && (s.tparams.is_empty()
                            || !self.any_field(Query::IsCopy, ty, s, tps, seen, |i, t, tps, s| {
                                !i.is_copy_in(t, tps, s)
                            }))
                } else if let Some(e) = self.enum_decl(n) {
                    e.copy
                        && (e.tparams.is_empty()
                            || !self.any_variant_field(
                                Query::IsCopy,
                                ty,
                                e,
                                tps,
                                seen,
                                |i, t, tps, s| !i.is_copy_in(t, tps, s),
                            ))
                } else {
                    false
                }
            }
            Ty::Answer(k) => k.copy,
            Ty::NewQueue
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Boxed(..)
            | Ty::Mem(_)
            | Ty::Slice(..)
            | Ty::Rc(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Mutex(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Dyn(..) => false,
        }
    }
    pub fn is_fix_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.asked_bool(Query::IsFix, ty, tps, Self::is_fix_in)
    }
    fn is_fix_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Param(n) => tp_lookup(tps, n).is_some_and(|tp| tp.bound.fix),
            Ty::Array(_, t) => self.is_fix_in(t, tps, seen),
            Ty::Named(n, ..) => {
                if let Some(s) = self.struct_decl(n) {
                    s.fix || self.any_field(Query::IsFix, ty, s, tps, seen, Self::is_fix_in)
                } else if let Some(e) = self.enum_decl(n) {
                    e.fix || self.any_variant_field(Query::IsFix, ty, e, tps, seen, Self::is_fix_in)
                } else {
                    false
                }
            }
            scalar_ty!()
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
            | Ty::Mutex(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => false,
        }
    }
    pub fn portable_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.asked_bool(Query::Portable, ty, tps, Self::portable_in)
    }
    fn portable_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Param(n) => tp_lookup(tps, n).is_some_and(|tp| tp.bound.portable),
            // An `Arc`'s count is atomic and its payload frozen: it goes where `T` may (decision
            // 775). An `Rc`'s count is plain.
            Ty::Rc(Count::Plain, ..) => false,
            Ty::Rc(Count::Atomic, _, t) => self.portable_in(t, tps, seen),
            Ty::Named(n, _, args) => {
                if let Some(s) = self.struct_decl(n) {
                    if let Some(ps) = &s.unsafe_portable {
                        // U3: the assertion stands for the fields (systems.md §3.2).
                        let arg = |p: &String| {
                            let i = s.tparams.iter().position(|tp| tp.name == *p)?;
                            args.get(i)
                        };
                        return !s.affine
                            && ps
                                .iter()
                                .all(|p| arg(p).is_none_or(|t| self.portable_in(t, tps, seen)));
                    }
                    !s.affine
                        && !self.any_field(Query::Portable, ty, s, tps, seen, |i, t, tps, seen| {
                            !i.portable_in(t, tps, seen)
                        })
                } else if let Some(e) = self.enum_decl(n) {
                    !e.affine
                        && !self.any_variant_field(
                            Query::Portable,
                            ty,
                            e,
                            tps,
                            seen,
                            |i, t, tps, seen| !i.portable_in(t, tps, seen),
                        )
                } else {
                    true
                }
            }
            // A slice view is a borrow of its elements, not a raw pointer (decision 429).
            Ty::Boxed(_, t)
            | Ty::Borrow(_, t, _)
            | Ty::RRef(_, t)
            | Ty::Gen(_, t)
            | Ty::Slots(t, _)
            | Ty::Mutex(t)
            | Ty::Slice(t)
            | Ty::Array(_, t) => self.portable_in(t, tps, seen),
            // Storing or loading a pointer is no dereference (decision 2000): the cell is
            // portable, and what is reached through what it holds is `unsafe` code's.
            Ty::Atomic(t) => matches!(**t, Ty::Ptr(..)) || self.portable_in(t, tps, seen),
            Ty::Answer(k) => k.portable,
            // A tracked or pool owner's release runs the glue of what it stores, wherever the
            // owner is (R-RegionRef clause 6): it moves to another thread with that storage.
            Ty::Owner(_, _, ts) => ts.iter().all(|t| self.portable_in(t, tps, seen)),
            // A `dyn` box holds only portable copies and `dyn` boxes (R-Dyn clause 3).
            Ty::Dyn(..) => true,
            Ty::Ptr(..) => false,
            plain_ty!()
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Fn(_) => true,
        }
    }
    /// Whether a value of `ty` can hold a borrow, through fields and owning or region pointers.
    /// A closure holds borrows of its by-reference captures, a `dyn` box marked `&` its `&`
    /// copies (R-Dyn clause 3; an unmarked one holds none), a `Slots` table and a region owner
    /// of their backing allocator's (R-FrameAlloc, R-Owner). A type parameter may, unless it is
    /// `owned` (R-TypeBound clause 3): with no `tps`, every one may.
    pub fn carries_borrow(&self, ty: &Ty) -> bool {
        self.carries_borrow_with(ty, TParams::NONE)
    }
    pub fn carries_borrow_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.asked_bool(Query::CarriesBorrow, ty, tps, Self::carries_borrow_in)
    }
    fn carries_borrow_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Param(n) => tp_lookup(tps, n).is_none_or(|tp| !tp.bound.owned),
            Ty::Dyn(_, _, h, _) => *h == DynHolds::Borrows,
            Ty::Borrow(..) | Ty::Fn(..) | Ty::Slots(..) | Ty::NewSlots | Ty::Owner(..) => true,
            Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.carries_borrow_in(t, tps, seen),
            Ty::Named(..) => {
                let q = Query::CarriesBorrow;
                self.named_any(q, ty, tps, seen, |i, t, tps, s| {
                    i.carries_borrow_in(t, tps, s)
                })
            }
            plain_ty!()
            | Ty::NewQueue
            | Ty::Fd
            | Ty::Group
            | Ty::Answer(_)
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_) => false,
        }
    }
    /// Whether code that re-points a value of `ty` may make it hold a borrow of a place
    /// (W-ClosureBorrow clause 6), as `carries_borrow` walks it. A region owner or a
    /// `Slots` table holds borrows of capability instances only, and a `fn` value is never
    /// re-pointed (W-FnValue clause 3): what it borrows is its captures', each re-pointed on its
    /// own. With `shape`, only of a place holding a shape (`holds_variant`), which a borrow
    /// taken through a non-unique path carries `Shared` for (R-ShapeStable clause 1).
    pub(in crate::check) fn repoints_to_place(&self, ty: &Ty, shape: bool) -> bool {
        let walk = || Answer::Bool(self.repoints_to_place_in(ty, shape, self.walk().top()));
        let key = (Query::RepointsToPlace, u8::from(shape));
        self.asked(key, ty, TParams::NONE, walk, Answer::bool)
    }
    fn repoints_to_place_in(&self, ty: &Ty, shape: bool, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Borrow(_, t, _) => {
                let tps = TParams::NONE;
                !shape
                    || self.holds_variant_in(t, tps, seen)
                    || self.repoints_to_place_in(t, shape, seen)
            }
            Ty::Param(_) => true,
            Ty::Dyn(_, _, h, _) => *h == DynHolds::Borrows,
            Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.repoints_to_place_in(t, shape, seen),
            Ty::Named(..) => {
                let q = if shape {
                    Query::RepointsToShape
                } else {
                    Query::RepointsToPlace
                };
                self.named_any(q, ty, TParams::NONE, seen, |i, t, _, s| {
                    i.repoints_to_place_in(t, shape, s)
                })
            }
            scalar_ty!()
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_) => false,
        }
    }
    /// Whether code that does not name a local of type `ty`, nor borrow it `&mut`, may re-point
    /// a borrow it holds (W-ClosureBorrow clause 6): one lying past a step out of the local's
    /// own storage, which another way there may reach, or in a part the type does not show. A
    /// borrow in the storage itself, in a field, a payload or an array's element, changes by
    /// the local's name alone. Every type is named here, so a new one says which it is.
    pub(in crate::check) fn repointed_unnamed(&self, ty: &Ty) -> bool {
        self.asked_bool(
            Query::RepointedUnnamed,
            ty,
            TParams::NONE,
            Self::repointed_unnamed_in,
        )
    }
    fn repointed_unnamed_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Array(_, t) => self.repointed_unnamed_in(t, tps, seen),
            Ty::Named(..) => {
                let q = Query::RepointedUnnamed;
                self.named_any(q, ty, tps, seen, Self::repointed_unnamed_in)
            }
            Ty::Borrow(_, t, _)
            | Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t) => self.carries_borrow_in(t, tps, seen),
            // What these hold their type does not show.
            Ty::Param(_)
            | Ty::Answer(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::NewQueue
            | Ty::Slots(..)
            | Ty::NewSlots
            | Ty::Owner(..) => true,
            Ty::Dyn(_, _, h, _) => *h == DynHolds::Borrows,
            // A `fn` value is never re-pointed (W-FnValue clause 3): what it borrows is its
            // captures', each re-pointed on its own.
            Ty::Fn(_) => false,
            plain_ty!() | Ty::Fd | Ty::Group | Ty::Mem(_) | Ty::Atomic(_) => false,
        }
    }
    /// Whether a value of `ty` can reach storage through an exclusive borrow, which a callee
    /// may store into. Behind an `&` only interior-mutable storage counts
    /// (`interior_mut_borrow_in`; decision 652).
    fn has_mut_borrow(&self, ty: &Ty) -> bool {
        self.has_mut_borrow_with(ty, TParams::NONE)
    }
    pub fn has_mut_borrow_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.asked_bool(Query::HasMutBorrow, ty, tps, Self::has_mut_borrow_in)
    }
    fn has_mut_borrow_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            // An `owned` parameter holds no borrow at all (R-TypeBound clause 3).
            Ty::Param(n) => tp_lookup(tps, n).is_none_or(|tp| !tp.bound.copy && !tp.bound.owned),
            Ty::Answer(k) => !k.copy,
            Ty::Borrow(Mutability::Mut, ..) => true,
            // A shared borrow freezes what it reaches (W-Type clause 15): nothing writes or
            // copies an `&mut` out through it, so only interior-mutable storage behind it, a
            // `Mutex` payload or what a handle reaches, can be handed a borrow to keep.
            Ty::Borrow(Mutability::Shared, t, _) => self.interior_mut_borrow_in(t, tps, seen),
            Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.has_mut_borrow_in(t, tps, seen),
            Ty::Named(..) => {
                self.named_any(Query::HasMutBorrow, ty, tps, seen, Self::has_mut_borrow_in)
            }
            plain_ty!()
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => false,
        }
    }
    /// `has_mut_borrow` for storage behind a shared borrow, which is frozen: only what a handle
    /// (`Ref`, `Rc`, `Gen`) reaches (`handle_payload_in`), or a `Mutex` payload, may still be
    /// written there; an `Arc`'s payload is frozen too. The payload is written whole through the `&mut` its
    /// `with_lock` callback is handed, so it counts as an `&mut` does: one that can hold a
    /// borrow can be handed one to keep. A type parameter is opaque to the code unit that holds
    /// it, which can write nothing of it, and a capability's clauses handed it keep no borrow
    /// they do not declare (`keep`); one the unit may hand an op declaring a `keep` parameter
    /// (`TypeBoundDecl::kept`) may be a type with a `Mutex` that op's clause stores into. An
    /// `&mut` held there is frozen as an `&` is, and read through as one: what it points to is
    /// walked the same way, at every depth (`& &mut Rc S2` reaches the `&mut` the handle's
    /// payload holds; decision 7317).
    fn interior_mut_borrow_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Param(n) => tp_lookup(tps, n)
                .is_some_and(|tp| tp.bound.kept && !tp.bound.copy && !tp.bound.owned),
            Ty::Borrow(_, t, _)
            | Ty::Boxed(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Rc(Count::Atomic, _, t)
            | Ty::Array(_, t) => self.interior_mut_borrow_in(t, tps, seen),
            // One walk asks both: each query enters an instance once (`Query::joins`).
            Ty::Mutex(t) => {
                self.carries_borrow_in(t, tps, seen) || self.has_mut_borrow_in(t, tps, seen)
            }
            Ty::RRef(_, t) | Ty::Gen(_, t) | Ty::Rc(Count::Plain, _, t) => {
                self.handle_payload_in(t, tps, seen)
            }
            Ty::Answer(k) => !k.copy,
            Ty::Named(..) => self.named_any(
                Query::InteriorMutBorrow,
                ty,
                tps,
                seen,
                Self::interior_mut_borrow_in,
            ),
            plain_ty!()
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => false,
        }
    }
    /// `interior_mut_borrow_in` for a handle's payload (`Ref`, `Rc`, `Gen`) behind an `&`,
    /// storage every copy of the handle reaches: what an `&mut` there reaches, and what the
    /// payload's interior-mutable storage can be handed to keep, a `Mutex` holding a borrow at
    /// any depth below the handle (`& Rc<Mutex<Option<&Int>>>`) as much as one right behind
    /// the `&`. A handle held by value is moved or copied whole: a callee storing past it is
    /// judged where it stores, at the handle's cell (R-Store clauses 2, 3).
    fn handle_payload_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        self.has_mut_borrow_in(ty, tps, seen) || self.interior_mut_borrow_in(ty, tps, seen)
    }
    /// Whether a value of `ty` reaches an `&mut` on no shared-reached path (W-Type clause 15):
    /// through owned fields, `Box`es and `&mut`s only. Past an `&T`, an `Arc`, an `Rc`, a `Ref`
    /// or a `Gen` an `&mut` is a shared borrow, and a `Mutex` payload is written only under its
    /// lock, so a copy of such a value writes nothing the place it came from does not.
    pub fn exclusive_mut_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.asked_bool(
            Query::ExclusiveMut,
            ty,
            tps,
            Self::exclusive_mut_in::<false>,
        )
    }
    /// `exclusive_mut_with`, a raw pointer's pointee its holder's own (`Buf<&mut T>`).
    pub fn owned_mut_with(&self, ty: &Ty, tps: TParams<'_>) -> bool {
        self.asked_bool(Query::OwnedMut, ty, tps, Self::exclusive_mut_in::<true>)
    }
    fn exclusive_mut_in<const RAW: bool>(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Param(_) | Ty::Answer(_) | Ty::Borrow(Mutability::Mut, ..) => {
                self.has_mut_borrow_in(ty, tps, seen)
            }
            Ty::Boxed(_, t) | Ty::Array(_, t) | Ty::Slice(t) => {
                self.exclusive_mut_in::<RAW>(t, tps, seen)
            }
            Ty::Ptr(_, t) if RAW => self.exclusive_mut_in::<RAW>(t, tps, seen),
            Ty::Named(..) => {
                let query = if RAW {
                    Query::OwnedMut
                } else {
                    Query::ExclusiveMut
                };
                self.named_any(query, ty, tps, seen, Self::exclusive_mut_in::<RAW>)
            }
            Ty::Borrow(Mutability::Shared, ..)
            | Ty::Ptr(..)
            | Ty::RRef(..)
            | Ty::Gen(..)
            | Ty::Rc(..)
            | Ty::Mutex(_)
            | plain_ty!()
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => false,
        }
    }
    /// What a walk enters once (`Seen::visit`): the instance, so a nested instance of the same
    /// type (`W<W<Box[_] Int>>`) is still visited. Instances are finitely many unless a use is
    /// expansive (W-Type), and then the declaration is the key.
    pub(in crate::check) fn seen_key<'a>(
        &self,
        n: &'a str,
        home: Option<&'a str>,
        args: &'a [Ty],
    ) -> SeenKey<'a> {
        if self.expansive.is_empty() {
            (n, home, args)
        } else {
            (n, None, &[])
        }
    }
    /// `t` as a walk that keeps types enters it once: itself, or, where a use is expansive and
    /// its instances never repeat, each declaration it names without arguments (`seen_key`).
    pub(in crate::check) fn once(&self, t: &Ty) -> Ty {
        match self.finite() {
            true => t.clone(),
            false => t.erase_args(),
        }
    }
    /// A type walk of this program (`Walk`), keyed as `seen_key` keys it.
    pub(in crate::check) fn walk(&self) -> Walk {
        Walk {
            entered: RefCell::default(),
            ids: RefCell::default(),
            instances: self.expansive.is_empty(),
        }
    }
    /// `read` of the answer `walk` gives to `query` (with the entry point's own `flags`) at the
    /// root type `ty` under `tps`, walked once per index when `tps` is empty: a walk reads
    /// nothing but these and the declarations, and a check asks the same few types at every
    /// use, each walk passing every declaration its type reaches, which made checking a
    /// program whose types grow with it quadratic (docs/research/check-scaling.md). A type
    /// naming no struct or enum is walked each time: that walk costs less than the lookup. So
    /// is one asked under type parameters: a scope's are asked of few types, and its list
    /// costs more to name than the walks it would save.
    fn asked<R>(
        &self,
        (query, flags): (Query, u8),
        ty: &Ty,
        tps: TParams<'_>,
        walk: impl FnOnce() -> Answer,
        read: impl FnOnce(&Answer) -> R,
    ) -> R {
        if !kept_at(ty, tps) {
            return read(&walk());
        }
        let t = match self
            .answers
            .read()
            .expect("walk memo")
            .kept((query, flags), ty)
        {
            Ok(answer) => return read(answer),
            Err(t) => t,
        };
        let answer = walk();
        let r = read(&answer);
        (self.answers.write().expect("walk memo")).keep((query, flags), ty, t, answer);
        r
    }
    /// The boolean walk `walk`'s root answer at `ty` under `tps`, kept (`asked`).
    fn asked_bool(
        &self,
        query: Query,
        ty: &Ty,
        tps: TParams<'_>,
        walk: impl FnOnce(&Self, &Ty, TParams<'_>, Seen<'_>) -> bool,
    ) -> bool {
        let answer = || Answer::Bool(walk(self, ty, tps, self.walk().top()));
        self.asked((query, 0), ty, tps, answer, Answer::bool)
    }
    /// Whether `borrow`, if it points into storage of type `storage`, points at it whole: no
    /// part of it is a pointee.
    pub(in crate::check) fn points_whole(&self, borrow: &Ty, storage: &Ty) -> bool {
        let Ty::Borrow(_, to, _) = borrow else {
            return false;
        };
        let mut parts = Vec::new();
        self.expansive.is_empty()
            && self.parts_in(storage, &mut parts, self.walk().top())
            && !parts[1..].iter().any(|p| may_same(to, p, &[]))
    }
    /// What a value of type `t` stores, itself first (`parts_in`); `None` where a part may be or
    /// hold anything.
    pub(in crate::check) fn parts_seen(&self, t: &Ty) -> Option<Vec<Ty>> {
        let mut parts = Vec::new();
        (self.expansive.is_empty() && self.parts_in(t, &mut parts, self.walk().top()))
            .then_some(parts)
    }
    /// Whether storage of type `storage` may hold a value of type `t`, whole or as a part.
    pub(in crate::check) fn may_store(&self, storage: &Ty, t: &Ty) -> bool {
        self.stores(storage, t) != Some(false)
    }
    /// `may_store`; `None` where only a part no type says, a handle's target or a type
    /// parameter's value, might.
    pub(in crate::check) fn stores(&self, storage: &Ty, t: &Ty) -> Option<bool> {
        if !self.expansive.is_empty() {
            return None;
        }
        let mut parts = Vec::new();
        let seen = self.parts_in(storage, &mut parts, self.walk().top());
        let says = |p: &&Ty| !matches!(p, Ty::Param(_) | Ty::Answer(_) | Ty::Error);
        match parts.iter().filter(says).any(|p| may_same(t, p, &[])) {
            true => Some(true),
            false => seen.then_some(false),
        }
    }
    /// Whether a value of type `t` may be the whole of storage of type `storage`, not a part.
    pub(in crate::check) fn may_be_whole(&self, t: &Ty, storage: &Ty) -> bool {
        !self.expansive.is_empty() || may_same(t, storage, &[])
    }
    /// Whether a value of type `holder` may reach storage of type `storage`: through the
    /// borrows among its parts and theirs, a borrow whose pointee may be one of `storage`'s
    /// parts. A part is the type itself and what it stores through fields, payloads, boxes and
    /// cells; an opaque one (abstract, a closure, a handle, an owner, a continuation) may hold
    /// or be anything, and so may every type of a program with an expansive cycle (W-Type).
    pub fn may_borrow_into(&self, holder: &Ty, storage: &Ty) -> bool {
        self.borrows_into(holder, storage, false)
    }
    /// `may_borrow_into` through the borrows among `holder`'s own parts a write may go
    /// through only: whether an `&mut` among them, or an `&` to storage written through it
    /// (`has_mut_borrow`), may point into storage of type `storage` directly, not through what
    /// it points at. What a shared borrow points at is frozen (W-Type clause 15).
    pub(in crate::check) fn may_write_into(&self, holder: &Ty, storage: &Ty) -> bool {
        self.borrows_into(holder, storage, true)
    }
    /// Whether a borrow a value of type `holder` holds, or one below it, may be of a `fn` value.
    pub(in crate::check) fn may_point_at_code(&self, holder: &Ty) -> bool {
        !self.expansive.is_empty()
            || (self.pointees(holder, false))
                .is_none_or(|ps| ps.iter().any(|p| matches!(p, Ty::Fn(..) | Ty::Param(_))))
    }
    /// The answer reads the two types and the declarations alone, and a call asks it of each
    /// argument's storage and every node it hands: kept by the types' numbers. A pair naming no
    /// declaration walks no field, so is not worth keeping.
    fn borrows_into(&self, holder: &Ty, storage: &Ty, written: bool) -> bool {
        if !self.expansive.is_empty() {
            return true;
        }
        let parts_of = || {
            let mut parts = Vec::new();
            (self.parts_in(storage, &mut parts, self.walk().top())).then(|| parts.into())
        };
        let meet = |parts: &Option<Arc<[Ty]>>, pointees: &Option<Arc<[Ty]>>| match (parts, pointees)
        {
            (Some(parts), Some(pointees)) => {
                (pointees.iter()).any(|v| parts.iter().any(|p| may_same(v, p, &[])))
            }
            _ => true,
        };
        if !names_decl(holder) && !names_decl(storage) {
            return meet(&parts_of(), &self.pointees(holder, written));
        }
        let (parts, pointees) = {
            let a = self.answers.read().expect("walk memo");
            let ids = (a.tys.get(holder).copied(), a.tys.get(storage).copied());
            if let (Some(h), Some(s)) = ids
                && let Some(&b) = a.borrows.get(&(h, s, written))
            {
                return b;
            }
            (
                ids.1.and_then(|s| a.parts.get(&s)).cloned(),
                ids.0.and_then(|h| a.pointees.get(&(h, written))).cloned(),
            )
        };
        let parts = parts.unwrap_or_else(parts_of);
        let pointees = pointees.unwrap_or_else(|| self.pointees(holder, written));
        let b = meet(&parts, &pointees);
        let mut a = self.answers.write().expect("walk memo");
        let (h, s) = (a.ty_id(holder), a.ty_id(storage));
        a.borrows.insert((h, s, written), b);
        a.parts.entry(s).or_insert(parts);
        a.pointees.entry((h, written)).or_insert(pointees);
        b
    }
    /// Whether what a value of type `handed` borrows can be stored in no part of a value of type
    /// `holder` (R-Store clause 16): every borrow `handed` holds or reaches is shared, every one
    /// `holder` does is an `&mut`, which no code makes of a shared one (W-Type clause 15), and
    /// neither has an opaque part or a raw pointer.
    pub(in crate::check) fn borrows_unlike(&self, handed: &Ty, holder: &Ty) -> bool {
        let all = |t: &Ty, m: Mutability| {
            let mut reached = Vec::new();
            if !self.parts_in(t, &mut reached, self.walk().top()) {
                return false;
            }
            let (mut i, mut walked) = (0, Vec::new());
            while i < reached.len() {
                if matches!(reached[i], Ty::Ptr(..)) {
                    return false;
                }
                if let Ty::Borrow(n, v, _) = &reached[i] {
                    if *n != m {
                        return false;
                    }
                    let v = (**v).clone();
                    if !walked.contains(&v) {
                        if !self.parts_in(&v, &mut reached, self.walk().top()) {
                            return false;
                        }
                        walked.push(v);
                    }
                }
                i += 1;
            }
            !walked.is_empty()
        };
        self.expansive.is_empty() && all(handed, Mutability::Shared) && all(holder, Mutability::Mut)
    }
    /// Whether a value of type `holder` may reach what a borrow that one of type `lent` holds or
    /// reaches points at. An allocator's block is asked nothing: a `resize` clause is lent one, and
    /// what may be made of it is R-UnsafeScope's.
    pub(in crate::check) fn may_borrow_of(&self, holder: &Ty, lent: &Ty) -> bool {
        let block = |t: &Ty| matches!(t, Ty::Borrow(_, v, _) if matches!(**v, Ty::Mem(..)));
        !block(lent)
            && (!self.expansive.is_empty()
                || (self.pointees(lent, false))
                    .is_none_or(|ps| ps.iter().any(|p| self.may_borrow_into(holder, p))))
    }
    /// What the borrows among `holder`'s parts, and among theirs, point to; with `written`, what
    /// those among its own parts a write goes through do. `None` where one of them is opaque.
    fn pointees(&self, holder: &Ty, written: bool) -> Option<Arc<[Ty]>> {
        let mut reached = Vec::new();
        if !self.parts_in(holder, &mut reached, self.walk().top()) {
            return None;
        }
        let mut pointees: Vec<Ty> = Vec::new();
        let mut i = 0;
        while i < reached.len() {
            if let Ty::Borrow(m, v, _) = &reached[i]
                && !pointees.contains(v)
                && (!written || *m == Mutability::Mut || self.has_mut_borrow(&reached[i]))
            {
                let v = (**v).clone();
                if !written && !self.parts_in(&v, &mut reached, self.walk().top()) {
                    return None;
                }
                pointees.push(v);
            }
            i += 1;
        }
        Some(pointees.into())
    }
    /// Whether storage of type `storage` holds a pointer into `foreign`, which alone is cast to one
    /// of another type (R-Provenance clause 5): what a borrow made of it points at no type there
    /// says (R-Escape clause 2).
    pub(in crate::check) fn holds_foreign(&self, storage: &Ty) -> bool {
        let mut parts = Vec::new();
        self.parts_in(storage, &mut parts, self.walk().top());
        (parts.iter()).any(|t| matches!(t, Ty::Ptr(r, _) if r == crate::syntax::FOREIGN_REGION))
    }
    /// Whether an `&mut` of `pointee` may point into storage of type `storage` at a part this
    /// code sees: an opaque one is no other type, though code that knows it might tell.
    pub(in crate::check) fn points_in_sight(&self, pointee: &Ty, storage: &Ty) -> bool {
        if !self.expansive.is_empty() {
            return true;
        }
        let mut parts = Vec::new();
        self.parts_in(storage, &mut parts, self.walk().top());
        let mut names = Vec::new();
        super::tywalk::ty_params(pointee, &mut names);
        super::tywalk::ty_params(storage, &mut names);
        let closed: Vec<&str> = names.iter().map(String::as_str).collect();
        parts.iter().any(|p| may_same(pointee, p, &closed))
    }
    /// Pushes `ty` and the types it stores (`may_borrow_into`); false at an opaque part.
    fn parts_in(&self, ty: &Ty, out: &mut Vec<Ty>, seen: Seen<'_>) -> bool {
        out.push(ty.clone());
        match ty {
            // An erroneous type is opaque.
            plain_ty!() => *ty != Ty::Error,
            Ty::Group | Ty::Borrow(..) => true,
            // A descriptor lends its mapping's bytes (`map_bytes`), a block its own (`mem_ptr`).
            Ty::Fd | Ty::Mem(_) => {
                let byte = Ty::Fixed(IntTy::U8);
                out.extend([Ty::Slice(Box::new(byte.clone())), byte]);
                true
            }
            Ty::Boxed(_, t) | Ty::Mutex(t) | Ty::Atomic(t) | Ty::Array(_, t) | Ty::Slice(t) => {
                self.parts_in(t, out, seen)
            }
            // The elements raw storage holds, lent one by one or as a view.
            Ty::Ptr(_, t) => {
                out.push(Ty::Slice(t.clone()));
                self.parts_in(t, out, seen)
            }
            Ty::Named(n, _, args) => {
                if !self.declares(n) {
                    return false;
                }
                let key = self.seen_key(n, None, args);
                seen.visit(Query::Parts, ty, key, true, || {
                    let fields = self.fields_at(n, args).unwrap_or_default();
                    let mut sees = true;
                    for f in fields.iter() {
                        sees &= self.parts_in(f, out, seen);
                    }
                    sees
                })
            }
            Ty::NewQueue
            | Ty::NewSlots
            | Ty::Answer(_)
            | Ty::RRef(..)
            | Ty::Gen(..)
            | Ty::Rc(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Param(_) => false,
        }
    }
    /// Whether a value of type `result`, handed back by a call given a borrow of storage of
    /// type `storage`, may borrow into a shape that storage holds or reaches through its
    /// borrows (R-ShapeStable clause 10): a borrow the result holds or reaches whose pointee may
    /// be a part lying in such a shape (`stored_parts`). A borrow that can point only at the
    /// storage whole or at a part outside every shape (an `&mut List` taken from an
    /// `&mut List`, where no `List` lies in a payload or among elements) keeps no shape. An
    /// opaque part of either may be anything, and so may every type of a program with an
    /// expansive cycle (W-Type), but a type parameter among `closed` (`closed_params`, clause
    /// 12), which the code forming the borrow sees as a part with none of its own, the same type
    /// only as itself or a parameter not closed.
    pub(in crate::check) fn may_borrow_into_shape(
        &self,
        result: &Ty,
        storage: &Ty,
        closed: &[&str],
    ) -> bool {
        if !self.expansive.is_empty() {
            return true;
        }
        // The answer reads the two types, the declarations and `closed` alone (a closed name
        // is read wherever a type parameter is met, also one a type omitting a declaration's
        // argument leaves, `Instance::field`): kept by the types' numbers and the closed names.
        // A pair naming no declaration walks no field, so is not worth keeping.
        if !names_decl(result) && !names_decl(storage) {
            return self.borrows_into_shape(result, storage, closed);
        }
        if let Some(b) = (self.answers.read().expect("walk memo")).shape(result, storage, closed) {
            return b;
        }
        let b = self.borrows_into_shape(result, storage, closed);
        (self.answers.write().expect("walk memo")).keep_shape(result, storage, closed, b);
        b
    }
    /// Appends the borrow positions of `ty` (`Checker::borrow_positions`) to `out`: those
    /// `walk` appends, kept by the type's number when it names a declaration. The list reads
    /// the type, the declarations and `finite` alone, none of which changes once the index is
    /// built.
    pub(in crate::check) fn positions(
        &self,
        ty: &Ty,
        out: &mut Vec<Ty>,
        walk: impl FnOnce(&Ty, &mut Vec<Ty>),
    ) {
        if !names_decl(ty) {
            return walk(ty, out);
        }
        let kept = {
            let a = self.answers.read().expect("walk memo");
            (a.tys.get(ty)).and_then(|t| a.positions.get(t)).cloned()
        };
        let list: Arc<[Ty]> = match kept {
            Some(l) => l,
            None => {
                let mut fresh = Vec::new();
                walk(ty, &mut fresh);
                let l: Arc<[Ty]> = fresh.into();
                let mut a = self.answers.write().expect("walk memo");
                let t = a.ty_id(ty);
                a.positions.insert(t, Arc::clone(&l));
                l
            }
        };
        out.extend(list.iter().cloned());
    }
    /// Whether what a value of `ty` reaches is plain data (`layout::plain_reach`, which `walk`
    /// asks), kept as `positions` keeps the borrow positions: native lowering asks it of every
    /// borrowed parameter of every instance.
    pub(in crate::check) fn plain(&self, ty: &Ty, walk: impl FnOnce(&Ty) -> bool) -> bool {
        if !names_decl(ty) {
            return walk(ty);
        }
        {
            let a = self.answers.read().expect("walk memo");
            if let Some(&b) = (a.tys.get(ty)).and_then(|t| a.plain.get(t)) {
                return b;
            }
        }
        let b = walk(ty);
        let mut a = self.answers.write().expect("walk memo");
        let t = a.ty_id(ty);
        a.plain.insert(t, b);
        b
    }
    /// The holder positions of `ty` (`Checker::holder_positions`), which `walk` finds, kept as
    /// `positions` keeps the borrow positions.
    pub(in crate::check) fn holders(
        &self,
        ty: &Ty,
        walk: impl FnOnce(&Ty) -> holders::Positions,
    ) -> Arc<holders::Positions> {
        if !names_decl(ty) {
            return Arc::new(walk(ty));
        }
        {
            let a = self.answers.read().expect("walk memo");
            if let Some(p) = (a.tys.get(ty)).and_then(|t| a.holders.get(t)) {
                return Arc::clone(p);
            }
        }
        let p = Arc::new(walk(ty));
        let mut a = self.answers.write().expect("walk memo");
        let t = a.ty_id(ty);
        a.holders.insert(t, Arc::clone(&p));
        p
    }
    /// `may_borrow_into_shape` of the shapes that a write of the storage may change: its own and
    /// those behind the `&mut`s it holds, not what it borrows shared, which is frozen (W-Type
    /// clause 15) where it holds no cell and no handle.
    pub(in crate::check) fn may_borrow_into_own_shape(&self, result: &Ty, storage: &Ty) -> bool {
        !self.expansive.is_empty()
            || self.meets_shape(result, self.parts_of(storage, &[], true), &[])
    }
    /// Whether a shared borrow of a `t` freezes every shape there (R-ShapeStable clause 6): it
    /// holds no cell and no handle on the way to them. A type parameter is a part of its own,
    /// since nothing borrows past a lock that one of its values holds.
    pub(in crate::check) fn freezes(&self, t: &Ty) -> bool {
        // The parts of a type that grows in its argument have no end (W-Type clause 13).
        if !self.expansive.is_empty() {
            return false;
        }
        let mut params = Vec::new();
        super::tywalk::ty_params(t, &mut params);
        let closed: Vec<&str> = params.iter().map(|p| p.as_ref()).collect();
        (self.parts_of(t, &closed, false)).is_some_and(|ps| {
            !ps.iter()
                .any(|(t, _)| matches!(t, Ty::Mutex(_) | Ty::Atomic(_)))
        })
    }
    /// `may_borrow_into_shape`, walked.
    fn borrows_into_shape(&self, result: &Ty, storage: &Ty, closed: &[&str]) -> bool {
        self.meets_shape(result, self.stored_parts(storage, closed), closed)
    }
    fn meets_shape(&self, result: &Ty, stored: Option<Vec<(Ty, bool)>>, closed: &[&str]) -> bool {
        let Some(stored) = stored else {
            return true;
        };
        let shaped: Vec<&Ty> = (stored.iter())
            .filter(|(_, s)| *s)
            .map(|(t, _)| t)
            .collect();
        if shaped.is_empty() {
            return false;
        }
        let Some(held) = self.stored_parts(result, closed) else {
            return true;
        };
        (held.iter()).any(|(t, _)| {
            matches!(t, Ty::Borrow(_, v, _) if shaped.iter().any(|p| may_same(v, p, closed)))
        })
    }
    /// The types a value of `ty` stores, in place, behind pointers and through its borrows,
    /// each with whether it lies in a shape (R-ShapeStable clause 3), in no order: an enum's
    /// payloads and what they store in place, and the elements behind a raw pointer or in a
    /// slice, each element and a `Slice` of them. What a borrow points at is storage of its
    /// own, outside the shapes holding the borrow. `None` at an opaque part: abstract but for a
    /// type parameter among `closed`, which stores nothing, a closure, a handle, an owner, a
    /// continuation.
    fn stored_parts(&self, ty: &Ty, closed: &[&str]) -> Option<Vec<(Ty, bool)>> {
        self.parts_of(ty, closed, false)
    }
    /// `stored_parts`, where `own` past no shared borrow of what holds no cell and nothing opaque.
    fn parts_of(&self, ty: &Ty, closed: &[&str], own: bool) -> Option<Vec<(Ty, bool)>> {
        let mut work = vec![(ty.clone(), false)];
        let mut done: crate::fxhash::FxSet<(Ty, bool)> = Default::default();
        let mut slices = Vec::new();
        while let Some(at) = work.pop() {
            if done.contains(&at) {
                continue;
            }
            let (ty, inside) = &at;
            match ty {
                plain_ty!() => {
                    if *ty == Ty::Error {
                        return None;
                    }
                }
                Ty::Fd | Ty::Group | Ty::Mem(_) => {}
                Ty::Borrow(Mutability::Shared, t, _) if own => {
                    if !self.freezes(t) {
                        work.extend(self.parts_of(t, closed, false)?);
                    }
                }
                Ty::Borrow(_, t, _) => work.push(((**t).clone(), false)),
                Ty::Boxed(_, t) | Ty::Mutex(t) | Ty::Atomic(t) | Ty::Array(_, t) => {
                    work.push(((**t).clone(), *inside));
                }
                Ty::Ptr(_, t) | Ty::Slice(t) => {
                    slices.push((Ty::Slice(t.clone()), true));
                    work.push(((**t).clone(), true));
                }
                Ty::Named(n, _, args) => {
                    let fields = self.fields_at(n, args)?;
                    let payload = *inside || self.enum_decl(n).is_some();
                    work.extend(fields.into_iter().map(|f| (f, payload)));
                }
                Ty::NewQueue
                | Ty::NewSlots
                | Ty::Answer(_)
                | Ty::RRef(..)
                | Ty::Gen(..)
                | Ty::Rc(..)
                | Ty::Cont(..)
                | Ty::Queue(..)
                | Ty::Slots(..)
                | Ty::Owner(..)
                | Ty::Fn(_)
                | Ty::Dyn(..) => return None,
                Ty::Param(p) if !closed.contains(&p.as_str()) => return None,
                Ty::Param(_) => {}
            }
            done.insert(at);
        }
        Some(done.into_iter().chain(slices).collect())
    }
    /// Whether a value of `ty` holds a shape in its own storage, through fields and boxes: an
    /// enum's variant, or a raw-holding struct's storage, which writing it whole may change
    /// under a borrow into a payload or an element (R-ShapeStable).
    pub fn holds_variant(&self, ty: &Ty) -> bool {
        self.asked_bool(
            Query::HoldsVariant,
            ty,
            TParams::NONE,
            Self::holds_variant_in,
        )
    }
    fn holds_variant_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Boxed(_, t) | Ty::Array(_, t) => self.holds_variant_in(t, tps, seen),
            Ty::Named(n, ..) if self.enum_decl(n).is_some() => true,
            Ty::Named(n, ..) if self.raw_holding(n) => true,
            Ty::Named(..) => {
                self.named_any(Query::HoldsVariant, ty, tps, seen, Self::holds_variant_in)
            }
            scalar_ty!()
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
            | Ty::Mutex(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Param(_) => false,
        }
    }
    /// Whether a value of `ty` holds a synchronised cell in place (an `Atomic`, a `Mutex`),
    /// through fields and payloads, not behind a pointer, or may (a type parameter): a shared
    /// borrow of it lends a cell code can write through (R-UnsafeScope clause 6, decision 2282).
    pub fn synchronised(&self, ty: &Ty) -> bool {
        self.asked_bool(
            Query::Synchronised,
            ty,
            TParams::NONE,
            Self::synchronised_in,
        )
    }
    fn synchronised_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Atomic(_) | Ty::Mutex(_) | Ty::Param(_) => true,
            Ty::Array(_, t) => self.synchronised_in(t, tps, seen),
            Ty::Named(..) => {
                self.named_any(Query::Synchronised, ty, tps, seen, Self::synchronised_in)
            }
            scalar_ty!()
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
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => false,
        }
    }
    /// Whether a value of `ty` holds code typed at its own type: a callback, a `dyn` box or a
    /// continuation, through fields, payloads and pointers. A callee handed one may hand it
    /// a value of its type parameters, which that code sees at the instantiation (`met_tparams`).
    pub(in crate::check) fn holds_code(&self, ty: &Ty) -> bool {
        self.asked_bool(Query::HoldsCode, ty, TParams::NONE, Self::holds_code_in)
    }
    fn holds_code_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Fn(_) | Ty::Dyn(..) | Ty::Cont(..) | Ty::Queue(..) | Ty::Slots(..) => true,
            Ty::Borrow(_, t, _)
            | Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.holds_code_in(t, tps, seen),
            Ty::Owner(_, _, ts) => ts.iter().any(|t| self.holds_code_in(t, tps, seen)),
            Ty::Named(n, ..) if self.declares(n) => {
                self.named_any(Query::HoldsCode, ty, tps, seen, Self::holds_code_in)
            }
            Ty::Named(..) => true,
            scalar_ty!() | Ty::Mem(_) | Ty::Atomic(_) | Ty::Param(_) => false,
        }
    }
    /// Whether every type a value of `ty` reaches, through fields, payloads, type arguments,
    /// borrows of either kind, boxes and element storage, at any depth, is plain data the code
    /// sees whole: none is interior-mutable (`Mutex`, an `Atomic` that could hold a borrow), a
    /// handle (`Rc`, `Arc`, `Ref`, `Gen`), raw storage (`Ptr`, `Mem`), a region owner, code (a
    /// callback, a `dyn` box, a continuation and its tables), an answer, a type parameter or a
    /// type no declaration names, nor is the program's type graph expansive. Then no code handed
    /// a shared borrow of it stores through that borrow, though it know a type parameter's
    /// instance (an op's clause, a callback; R-Store clause 9, decision 12629).
    pub(in crate::check) fn plain_through_shared(&self, ty: &Ty) -> bool {
        self.expansive.is_empty()
            && !self.asked_bool(Query::Unplain, ty, TParams::NONE, |s, t, tps, seen| {
                s.unplain_walk(Query::Unplain, t, tps, seen)
            })
    }
    /// Whether `ty` is plain through shared borrows and reaches no `&mut` at any depth: then
    /// nothing handed a value of it, or a borrow of one, writes anything through it, so a
    /// handler field of it not declared `mut` is read-only for every clause and `finally`
    /// (R-HandOut clause 8). The same walk as `plain_through_shared` with an exclusive borrow
    /// one more unplain form, so the two cannot disagree on any other part.
    pub(in crate::check) fn plain_without_mut(&self, ty: &Ty) -> bool {
        self.expansive.is_empty()
            && !self.asked_bool(Query::UnplainOrMut, ty, TParams::NONE, |s, t, tps, seen| {
                s.unplain_walk(Query::UnplainOrMut, t, tps, seen)
            })
    }
    /// Whether code handed a shared borrow of `ty` may store a borrow through it: where `ty` is
    /// not plain (`plain_through_shared`), but for raw storage, whose elements such code only
    /// reads (a `Buf`'s; R-Store clause 14).
    pub(in crate::check) fn cell_in(&self, ty: &Ty) -> bool {
        !self.expansive.is_empty()
            || self.asked_bool(Query::Cell, ty, TParams::NONE, |s, t, tps, seen| {
                s.unplain_walk(Query::Cell, t, tps, seen)
            })
    }
    /// Whether some storage a value of type `t` is or reaches holds two borrows side by side, so
    /// that code may store in one part of the value a borrow another part brings (R-Store clause
    /// 18). Where each holds at most one (`&mut S`, `S { r: &mut Int }`), what a part may take is
    /// what it holds already. A part no type shows counts as two; a collection's elements as one
    /// (`&mut [&Int]`), being one storage, but where each leads to storage of its own that holds a
    /// borrow (`&mut [&mut &Int]`); a region owner's as none (clause 3).
    ///
    /// The type alone answers, so it is kept (`asked`): a type parameter reached is a part no type
    /// shows, whatever its bound, and one an `owned` bound would excuse is reached next.
    pub(in crate::check) fn borrows_beside(&self, t: &Ty) -> bool {
        self.asked_bool(Query::BorrowsBeside, t, TParams::NONE, |s, t, _, _| {
            s.borrows_beside_walk(t)
        })
    }
    /// `borrows_beside`'s walk.
    fn borrows_beside_walk(&self, t: &Ty) -> bool {
        let mut seen: FxSet<Ty> = FxSet::default();
        let mut levels = vec![t.clone()];
        while let Some(level) = levels.pop() {
            if !seen.insert(self.once(&level)) {
                continue;
            }
            let mut borrows = 0;
            let mut inside: FxSet<Ty> = FxSet::default();
            // Each type held by value, with whether it is one of a collection's elements.
            let mut work = vec![(level, false)];
            while let Some((t, many)) = work.pop() {
                match &t {
                    Ty::Borrow(_, i, _) | Ty::Rc(_, _, i) | Ty::RRef(_, i) | Ty::Gen(_, i)
                        if many && self.carries_borrow(i) =>
                    {
                        return true;
                    }
                    Ty::Borrow(_, i, _) => {
                        borrows += 1;
                        levels.push((**i).clone());
                    }
                    Ty::Ptr(_, i) | Ty::Array(_, i) | Ty::Slice(i) => {
                        work.push(((**i).clone(), true))
                    }
                    Ty::Boxed(_, i)
                    | Ty::Mutex(i)
                    | Ty::Atomic(i)
                    | Ty::Rc(_, _, i)
                    | Ty::RRef(_, i)
                    | Ty::Gen(_, i) => work.push(((**i).clone(), many)),
                    Ty::Named(n, _, args) => {
                        let Some(fields) = self.fields_at(n, args) else {
                            return true;
                        };
                        if inside.insert(self.once(&t)) {
                            work.extend(fields.into_iter().map(|f| (f, many)));
                        } else if self.carries_borrow(&t) {
                            // A type met twice by value holds its borrows twice.
                            borrows += 1;
                        }
                    }
                    Ty::Fn(_) | Ty::Owner(..) | Ty::Fd | Ty::Group | plain_ty!() => {}
                    Ty::Param(_)
                    | Ty::Answer(_)
                    | Ty::Dyn(..)
                    | Ty::Slots(..)
                    | Ty::NewSlots
                    | Ty::Cont(..)
                    | Ty::Queue(..)
                    | Ty::NewQueue
                    | Ty::Mem(_) => return true,
                }
                if borrows > 1 {
                    return true;
                }
            }
        }
        false
    }
    /// Whether a part a value of `ty` holds by value is opaque (`parts_in`) and may be, or hold,
    /// any borrow. A region owner or a handle is none: what is stored past it lies in its region
    /// (R-Store clause 3).
    pub(in crate::check) fn opaque_in(&self, ty: &Ty) -> bool {
        let mut parts = Vec::new();
        !self.expansive.is_empty()
            || !self.parts_in(ty, &mut parts, self.walk().top())
                && parts.iter().any(|p| match p {
                    Ty::Named(n, ..) => !self.declares(n),
                    Ty::NewQueue
                    | Ty::NewSlots
                    | Ty::Answer(_)
                    | Ty::Error
                    | Ty::Cont(..)
                    | Ty::Queue(..)
                    | Ty::Slots(..)
                    | Ty::Fn(_)
                    | Ty::Dyn(..)
                    | Ty::Param(_) => true,
                    _ => false,
                })
    }
    /// `plain_through_shared`'s complement, one part at a time, and with `query`
    /// `Query::UnplainOrMut` `plain_without_mut`'s, `Query::Cell` `cell_in`: every form of type is named, so a new one
    /// is a build error here, not a silent pass.
    fn unplain_walk(&self, query: Query, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Waker
            | Ty::Fd
            | Ty::Group
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(..)
            | Ty::Mask(..) => false,
            Ty::Borrow(Mutability::Mut, ..) if query == Query::UnplainOrMut => true,
            Ty::Ptr(_, t) if query == Query::Cell => self.unplain_walk(query, t, tps, seen),
            Ty::Borrow(_, t, _)
            | Ty::Boxed(_, t)
            | Ty::Slice(t)
            | Ty::Array(_, t)
            | Ty::Atomic(t) => self.unplain_walk(query, t, tps, seen),
            Ty::Named(n, ..) if self.declares(n) => {
                self.named_any(query, ty, tps, seen, |s, t, tps, seen| {
                    s.unplain_walk(query, t, tps, seen)
                })
            }
            Ty::Named(..)
            | Ty::Error
            | Ty::Mutex(_)
            | Ty::Rc(..)
            | Ty::RRef(..)
            | Ty::Gen(..)
            | Ty::Ptr(..)
            | Ty::Mem(_)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::NewQueue
            | Ty::Slots(..)
            | Ty::NewSlots
            | Ty::Answer(_)
            | Ty::Param(_) => true,
        }
    }
    /// Whether code handed a value of `ty` may write, through an `&mut` it reaches, storage
    /// holding an enum (R-ShapeStable).
    pub fn writes_variant(&self, ty: &Ty) -> bool {
        self.asked_bool(
            Query::WritesVariant,
            ty,
            TParams::NONE,
            Self::writes_variant_in,
        )
    }
    fn writes_variant_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Borrow(Mutability::Mut, t, _) => {
                self.holds_variant_in(t, tps, seen) || self.writes_variant_in(t, tps, seen)
            }
            Ty::Borrow(Mutability::Shared, t, _)
            | Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.writes_variant_in(t, tps, seen),
            Ty::Named(..) => {
                self.named_any(Query::WritesVariant, ty, tps, seen, Self::writes_variant_in)
            }
            scalar_ty!()
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Param(_) => false,
        }
    }
    /// Whether a place reached through a value of `ty`, through owned structure and borrows, may
    /// pass a `Ref`, `Rc` or `Gen` handle to storage holding a shape: a borrow of it is taken
    /// through a non-unique path (R-ShapeStable clause 1).
    pub(in crate::check) fn shape_behind_handle(&self, ty: &Ty) -> bool {
        self.asked_bool(
            Query::ShapeBehindHandle,
            ty,
            TParams::NONE,
            Self::shape_behind_handle_in,
        )
    }
    fn shape_behind_handle_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::RRef(_, t) | Ty::Rc(_, _, t) | Ty::Gen(_, t) => {
                self.holds_variant_in(t, tps, seen) || self.shape_behind_handle_in(t, tps, seen)
            }
            Ty::Borrow(_, t, _) | Ty::Boxed(_, t) | Ty::Mutex(t) | Ty::Array(_, t) => {
                self.shape_behind_handle_in(t, tps, seen)
            }
            Ty::Named(..) => {
                let q = Query::ShapeBehindHandle;
                self.named_any(q, ty, tps, seen, Self::shape_behind_handle_in)
            }
            scalar_ty!()
            | Ty::Ptr(..)
            | Ty::Mem(_)
            | Ty::Slice(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Param(_) => false,
        }
    }
    /// Whether storage of type `ty` may itself hold a value of a type parameter: behind no
    /// borrow, though past a box, a handle or a raw pointer, and in what no type shows.
    pub(in crate::check) fn holds_param(&self, ty: &Ty) -> bool {
        self.asked_bool(Query::HoldsParam, ty, TParams::NONE, Self::holds_param_in)
    }
    fn holds_param_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            plain_ty!()
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Atomic(_)
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Borrow(..) => false,
            Ty::Param(_)
            | Ty::Answer(_)
            | Ty::Fn(..)
            | Ty::Dyn(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Slots(..)
            | Ty::Owner(..) => true,
            Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::RRef(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Gen(_, t)
            | Ty::Boxed(_, t)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.holds_param_in(t, tps, seen),
            Ty::Named(n, ..) if self.declares(n) => {
                self.named_any(Query::HoldsParam, ty, tps, seen, Self::holds_param_in)
            }
            Ty::Named(..) => true,
        }
    }
    /// Whether code handed a value of `ty` may write storage a field term reads through a
    /// borrow (R-Fact): the value holds an `&mut`, a peer reference (`Ref`, `Rc`, `Gen`), a
    /// closure, a continuation, a region owner or a value of a type parameter, at any depth.
    /// Storage behind a shared borrow is written only through such a value.
    pub(in crate::check) fn may_write_through(&self, ty: &Ty) -> bool {
        self.asked_bool(Query::MayWrite, ty, TParams::NONE, Self::may_write_in)
    }
    /// Whether code handed a value of `ty` may write through it (R-Footprint clause 2):
    /// `may_write_through`, but an `&mut` behind a shared borrow is frozen (W-Type clause 15),
    /// up to a `Mutex` payload there.
    pub(in crate::check) fn writes_through(&self, ty: &Ty) -> bool {
        self.asked_bool(Query::MayWriteHeld, ty, TParams::NONE, Self::writes_held_in)
    }
    /// Whether a function whose parameter is declared as the shared borrow `ty` may write
    /// through it what its summary does not say: through a handle, code it is lent or a type
    /// parameter; what it writes under a `Mutex`, the summary does (R-Footprint clause 11).
    pub(in crate::check) fn writes_untold(&self, ty: &Ty) -> bool {
        self.asked_bool(
            Query::MayWriteUntold,
            ty,
            TParams::NONE,
            Self::writes_untold_in,
        )
    }
    fn may_write_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        self.may_write_as(Query::MayWrite, ty, tps, seen)
    }
    fn writes_held_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        self.may_write_as(Query::MayWriteHeld, ty, tps, seen)
    }
    fn writes_frozen_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        self.may_write_as(Query::MayWriteFrozen, ty, tps, seen)
    }
    fn writes_untold_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        self.may_write_as(Query::MayWriteUntold, ty, tps, seen)
    }
    /// `may_write_through`, `writes_through`, that behind a shared borrow, or `writes_untold`,
    /// by `query`. One question asks another afresh, never back, so a type that recurs ends.
    fn may_write_as(&self, query: Query, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        let frozen = matches!(query, Query::MayWriteFrozen | Query::MayWriteUntold);
        match ty {
            Ty::Borrow(Mutability::Mut, t, _) if frozen => self.may_write_as(query, t, tps, seen),
            Ty::Borrow(Mutability::Shared, t, _) if query == Query::MayWriteHeld => {
                self.asked_bool(Query::MayWriteFrozen, t, tps, Self::writes_frozen_in)
            }
            Ty::Mutex(t) if query == Query::MayWriteFrozen => {
                self.asked_bool(Query::MayWrite, t, tps, Self::may_write_in)
            }
            plain_ty!()
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Atomic(_)
            // Raw storage holds no field a term reads: writing through it is `unsafe` code's.
            | Ty::Ptr(..)
            | Ty::Slice(..) => false,
            Ty::Borrow(Mutability::Mut, ..)
            | Ty::RRef(..)
            | Ty::Rc(..)
            | Ty::Gen(..)
            | Ty::Fn(..)
            | Ty::Dyn(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::NewQueue
            | Ty::Slots(..)
            | Ty::NewSlots
            | Ty::Owner(..)
            | Ty::Answer(_)
            | Ty::Param(_) => true,
            Ty::Borrow(Mutability::Shared, t, _)
            | Ty::Boxed(_, t)
            | Ty::Mutex(t)
            | Ty::Array(_, t) => self.may_write_as(query, t, tps, seen),
            // A type argument counts where the fields hold it: under a raw pointer it is
            // element storage, no field.
            Ty::Named(n, ..) if self.declares(n) => {
                self.named_any(query, ty, tps, seen, |i, t, tps, seen| {
                    i.may_write_as(query, t, tps, seen)
                })
            }
            Ty::Named(..) => true,
        }
    }
    /// Whether a value of `ty` holds element storage: a `Ptr` or `Slice` among its fields,
    /// at any depth, or a value of a type parameter.
    pub(in crate::check) fn holds_elements(&self, ty: &Ty) -> bool {
        self.asked_bool(
            Query::HoldsElements,
            ty,
            TParams::NONE,
            Self::holds_elements_in,
        )
    }
    fn holds_elements_in(&self, ty: &Ty, tps: TParams<'_>, seen: Seen<'_>) -> bool {
        match ty {
            Ty::Ptr(..) | Ty::Slice(..) | Ty::Param(_) => true,
            Ty::Borrow(_, t, _) | Ty::Boxed(_, t) | Ty::Mutex(t) | Ty::Array(_, t) => {
                self.holds_elements_in(t, tps, seen)
            }
            Ty::Named(n, ..) if self.declares(n) => {
                self.named_any(Query::HoldsElements, ty, tps, seen, Self::holds_elements_in)
            }
            Ty::Named(..) => true,
            scalar_ty!()
            | Ty::RRef(..)
            | Ty::Mem(_)
            | Ty::Gen(..)
            | Ty::Rc(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => false,
        }
    }
    /// Whether `n` names a declared struct or enum (an unknown name may hold anything).
    fn declares(&self, n: &str) -> bool {
        self.struct_decl(n).is_some() || self.enum_decl(n).is_some()
    }
    /// Whether some field of `s`, which `ty` instantiates, satisfies `p`, which `query` names,
    /// the first time `seen`'s walk enters `ty` for it.
    fn any_field(
        &self,
        query: Query,
        ty: &Ty,
        s: &StructDecl,
        tps: TParams<'_>,
        seen: Seen<'_>,
        p: impl Fn(&Self, &Ty, TParams<'_>, Seen<'_>) -> bool,
    ) -> bool {
        let args = ty_args(ty);
        let key = self.seen_key(&s.name, None, args);
        seen.visit(query, ty, key, false, || {
            let inst = Instance::new(&s.tparams, args);
            (s.fields.iter()).any(|f| p(self, &inst.field(&f.ty), tps, seen))
        })
    }
    fn any_variant_field(
        &self,
        query: Query,
        ty: &Ty,
        e: &EnumDecl,
        tps: TParams<'_>,
        seen: Seen<'_>,
        p: impl Fn(&Self, &Ty, TParams<'_>, Seen<'_>) -> bool,
    ) -> bool {
        let args = ty_args(ty);
        let key = self.seen_key(&e.name, None, args);
        seen.visit(query, ty, key, false, || {
            let inst = Instance::new(&e.tparams, args);
            (e.variants.iter())
                .flat_map(|v| &v.fields)
                .any(|(t, _)| p(self, &inst.field(t), tps, seen))
        })
    }
    /// `any_field` or `any_variant_field` of the struct or enum `ty` names.
    fn named_any(
        &self,
        query: Query,
        ty: &Ty,
        tps: TParams<'_>,
        seen: Seen<'_>,
        p: impl Fn(&Self, &Ty, TParams<'_>, Seen<'_>) -> bool,
    ) -> bool {
        let Ty::Named(n, ..) = ty else {
            return false;
        };
        if let Some(s) = self.struct_decl(n) {
            self.any_field(query, ty, s, tps, seen, p)
        } else if let Some(e) = self.enum_decl(n) {
            self.any_variant_field(query, ty, e, tps, seen, p)
        } else {
            false
        }
    }
}

/// Whether a value of `t` holds a type parameter by value (`by_value_params`).
fn holds_by_value(t: &Ty) -> bool {
    let mut ps = Vec::new();
    by_value_params(t, &mut ps);
    !ps.is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A type walk's root answer is kept once per index by its whole key (`Index::asked`): asked
    /// again it is not walked again, one of a type naming no declaration, or asked under type
    /// parameters, is never kept, construction keeps none of the answers it asked while the
    /// declarations' facts were being decided, and an answer kept under a key differing in any
    /// one part is not taken.
    #[test]
    fn a_type_walk_answer_is_kept_by_its_whole_key() {
        let src = "struct D: destruct { id: Int } drop { }\nenum E: destruct { A(D), B(Int) }\nenum O<T>: destruct { S(T), N }\nstruct H<T>: destruct { o: O<T> } drop { }\nfn g<T>() -> Int { 1 }\nfn main() -> Int { 1 }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let memo = |idx: &Index| {
            let a = idx.answers.read().expect("walk memo");
            (a.kept.len(), a.walked)
        };
        let idx = Index::new(&prog);
        let (kept, w) = memo(&idx);
        assert_eq!(kept, 0);
        let e = Ty::Named("E".into(), None, Vec::new());
        let owns = idx.owns(&e, TParams::NONE);
        assert!(owns.any(Owns::GLUE));
        assert_eq!(
            (idx.owns(&e, TParams::NONE), memo(&idx)),
            (owns, (1, w + 1))
        );
        assert_eq!(
            (idx.owns(&Ty::Int, TParams::NONE), memo(&idx)),
            (Owns::NONE, (1, w + 1))
        );
        // Under type parameters, walked each time and kept by nothing.
        let g = prog.fns.iter().find(|f| f.name == "g").expect("g");
        let h = Ty::Named("H".into(), None, vec![Ty::Param("T".into())]);
        let under = idx.owns(&h, (&g.tparams).into());
        assert_eq!(
            (idx.owns(&h, (&g.tparams).into()), memo(&idx)),
            (under, (1, w + 1))
        );
        let fresh = Index::new(&prog);
        let wrong = Owns(!owns.0);
        let d = Ty::Named("D".into(), None, Vec::new());
        let mut a = fresh.answers.write().expect("walk memo");
        for (query, flags, ty) in [
            (Query::Destr, 0, &e),
            (Query::Owns, 1, &e),
            (Query::Owns, 0, &d),
        ] {
            let t = a.ty_id(ty);
            a.kept.insert((query, flags, t), Answer::Owns(wrong));
        }
        drop(a);
        assert_eq!(fresh.owns(&e, TParams::NONE), owns);
        let mut a = fresh.answers.write().expect("walk memo");
        let t = a.ty_id(&e);
        a.kept.insert((Query::Owns, 0, t), Answer::Owns(wrong));
        drop(a);
        assert_eq!(fresh.owns(&e, (&g.tparams).into()), owns);
    }

    /// `may_borrow_into_shape` keeps an answer by the two types and the closed type parameters
    /// it was asked under: one asked under other closed ones never takes it. Below, with `T`
    /// open an `O<T>`'s payload may be anything an `&Int` points at, with `T` closed it holds
    /// no `Int`; each order is asked of a fresh index.
    #[test]
    fn a_shape_answer_is_kept_by_its_closed_parameters() {
        let src = "enum O<T>: forget { S(T), N }\nfn main() -> Int { 1 }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let idx = Index::new(&prog);
        let shapes = |idx: &Index| {
            (idx.answers.read().expect("walk memo").shapes.values())
                .map(Vec::len)
                .sum::<usize>()
        };
        let int_ref = Ty::Borrow(Mutability::Shared, Box::new(Ty::Int), None);
        let result = Ty::Named("O".into(), None, vec![int_ref]);
        let storage = Ty::Named("O".into(), None, vec![Ty::Param("T".into())]);
        assert!(idx.may_borrow_into_shape(&result, &storage, &[]));
        assert_eq!(shapes(&idx), 1);
        assert!(idx.may_borrow_into_shape(&result, &storage, &[]));
        assert!(!idx.may_borrow_into_shape(&result, &storage, &["T"]));
        assert!(!idx.may_borrow_into_shape(&result, &storage, &["T"]));
        assert_eq!(shapes(&idx), 2);
        let fresh = Index::new(&prog);
        assert!(!fresh.may_borrow_into_shape(&result, &storage, &["T"]));
        assert!(fresh.may_borrow_into_shape(&result, &storage, &[]));
        assert_eq!(shapes(&fresh), 2);
    }

    /// A region walk's answer is kept by its entry point's flags as well as its type (`regions`):
    /// each pair below differs in one flag and in its answer (`storage_regions` reads type
    /// parameters as storage, `named_storage` a callback's signature, `handle_storage` no raw
    /// pointer, `copies_share_writer` a region owner, `state_handles` an `unsafe portable`
    /// struct by its arguments), so each walks its type once, whichever of the pair asks
    /// first, and neither takes the other's answer; one asked under type parameters reads
    /// their bounds.
    #[test]
    fn a_region_walk_answer_is_kept_by_its_flags() {
        let src = "struct C: forget { f: fn(Ref[heap] Int) -> Unit }\nstruct P: forget { p: Ptr[heap] Int }\nstruct O: forget { a: &Arena[heap] }\nstruct H<T>: forget { t: T }\nstruct U: forget unsafe portable { r: Ref[heap] Int }\nfn gc<T: copy>() -> Int { 1 }\nfn gn<T>() -> Int { 1 }\nfn main() -> Int { 1 }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let named = |n: &str, args: Vec<Ty>| Ty::Named(n.into(), None, args);
        let heap = || BTreeSet::from([Storage::Region("heap".into())]);
        type Ask = fn(&Index, &Ty) -> BTreeSet<Storage>;
        type Pair = (Ask, BTreeSet<Storage>);
        let plain: Ask = |idx, t| {
            let mut out = BTreeSet::new();
            idx.storage_regions(t, TParams::NONE, &mut out);
            out
        };
        let sig: Ask = |idx, t| {
            let mut out = BTreeSet::new();
            idx.named_storage(t, TParams::NONE, &mut out);
            out
        };
        let handles: Ask = |idx, t| {
            let mut out = BTreeSet::new();
            idx.handle_storage(t, TParams::NONE, &mut out);
            out
        };
        let refs: Ask = |idx, t| {
            let mut out = BTreeSet::new();
            idx.ref_regions(t, &mut out);
            out.into_iter().map(Storage::Region).collect()
        };
        let state: Ask = |idx, t| match idx.state_handles(t) {
            true => BTreeSet::from([Storage::Region("heap".into())]),
            false => BTreeSet::new(),
        };
        let copies: Ask = |idx, t| match idx.copies_share_writer(t) {
            true => BTreeSet::from([Storage::Region("heap".into())]),
            false => BTreeSet::new(),
        };
        let t = named("H", vec![Ty::Param("T".into())]);
        let param = BTreeSet::from([Storage::Param("T".into())]);
        let pairs: [(Ty, Pair, Pair); 8] = [
            (
                named("C", Vec::new()),
                (plain, BTreeSet::new()),
                (sig, heap()),
            ),
            (
                named("P", Vec::new()),
                (sig, heap()),
                (handles, BTreeSet::new()),
            ),
            // A raw pointer is a writer its copies share, and so is a borrow of a region owner,
            // which a reader's walk does not count.
            (
                named("P", Vec::new()),
                (copies, heap()),
                (handles, BTreeSet::new()),
            ),
            (
                named("O", Vec::new()),
                (refs, BTreeSet::new()),
                (copies, heap()),
            ),
            (t.clone(), (refs, BTreeSet::new()), (plain, param.clone())),
            (
                named("U", Vec::new()),
                (refs, heap()),
                (state, BTreeSet::new()),
            ),
            // Flags whose digits add up alike: the key is positional.
            (
                named("P", Vec::new()),
                (refs, heap()),
                (handles, BTreeSet::new()),
            ),
            (
                named("U", Vec::new()),
                (plain, heap()),
                (state, BTreeSet::new()),
            ),
        ];
        let walked = |idx: &Index| idx.answers.read().expect("walk memo").walked;
        for (ty, (a, want_a), (b, want_b)) in pairs {
            for a_first in [true, false] {
                let idx = Index::new(&prog);
                let w = walked(&idx);
                for _ in 0..2 {
                    let (got_a, got_b) = match a_first {
                        true => (a(&idx, &ty), b(&idx, &ty)),
                        false => {
                            let got_b = b(&idx, &ty);
                            (a(&idx, &ty), got_b)
                        }
                    };
                    assert_eq!((&got_a, &got_b), (&want_a, &want_b), "{ty:?}");
                }
                assert_eq!(walked(&idx), w + 2, "{ty:?}");
            }
        }
        // Under type parameters, by their bounds: a `copy` `T` holds no storage of its own.
        let scope = |n: &str| &prog.fns.iter().find(|f| f.name == n).expect(n).tparams;
        let idx = Index::new(&prog);
        let (mut copy, mut not) = (BTreeSet::new(), BTreeSet::new());
        idx.storage_regions(&t, scope("gc").into(), &mut copy);
        idx.storage_regions(&t, scope("gn").into(), &mut not);
        assert_eq!((copy, not), (BTreeSet::new(), param));
    }
}
