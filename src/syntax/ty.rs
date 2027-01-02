//! Types: `Ty` and its algebra (substitution, variance, sameness), the parts of a written
//! type (`FnTy`, `CapParam`, type parameters, origins) and their one-line text, the surface's
//! spelling included (`SurfaceTy`).

use std::fmt;
use std::sync::Arc;

use super::*;

/// The name of the struct or enum a `Ty::Named` names, and its home region: shared text, so
/// copying a type counts a reference where it copied each name (decision 11670). Compared,
/// ordered and hashed by its text alone, exactly as the `String` it replaced, so no map's
/// order and no output moves. It has no `Display`: `to_string` is `str`'s copy, not a
/// formatter's run, and a message prints it through `as_str`. Region names elsewhere and type
/// parameters' names stay `String`: shared too, they cost R10 0.5% more than they saved.
#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TyName(Arc<str>);

impl TyName {
    pub fn as_str(&self) -> &str {
        &self.0
    }
    /// The address of the shared text: equal for every clone of one name.
    pub fn addr(&self) -> usize {
        Arc::as_ptr(&self.0).cast::<u8>().addr()
    }
}

impl std::ops::Deref for TyName {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl AsRef<str> for TyName {
    fn as_ref(&self) -> &str {
        &self.0
    }
}

impl std::borrow::Borrow<str> for TyName {
    fn borrow(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for TyName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&*self.0, f)
    }
}

impl From<&str> for TyName {
    fn from(s: &str) -> Self {
        TyName(s.into())
    }
}

impl From<String> for TyName {
    fn from(s: String) -> Self {
        TyName(s.into())
    }
}

impl From<&String> for TyName {
    fn from(s: &String) -> Self {
        TyName(s.as_str().into())
    }
}

impl PartialEq<str> for TyName {
    fn eq(&self, o: &str) -> bool {
        *self.0 == *o
    }
}

impl PartialEq<&str> for TyName {
    fn eq(&self, o: &&str) -> bool {
        *self.0 == **o
    }
}

impl PartialEq<String> for TyName {
    fn eq(&self, o: &String) -> bool {
        *self.0 == **o
    }
}

impl PartialEq<TyName> for str {
    fn eq(&self, o: &TyName) -> bool {
        *self == *o.0
    }
}

impl PartialEq<TyName> for &str {
    fn eq(&self, o: &TyName) -> bool {
        **self == *o.0
    }
}

impl PartialEq<TyName> for String {
    fn eq(&self, o: &TyName) -> bool {
        **self == *o.0
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ty {
    Unit,
    Int,
    Bool,
    /// `char`: a Unicode scalar value, `0..=0x10FFFF` without the surrogates `0xD800..=0xDFFF`;
    /// 4 bytes, `copy`, `forget` and portable (R-Char).
    Char,
    Str,
    Never,
    /// Checker-internal: the type of an expression whose error was already reported; unifies with everything.
    Error,
    /// A struct value and, for a struct with home-relative fields, the region its home is
    /// (R-Home); written `N[r]`, and `N` alone means `N[_]` (design §4.5 rule 2). `None` exactly
    /// for structs whose fields never name `home`; `fill_homes` establishes this after parsing.
    /// The third field holds type arguments.
    Named(TyName, Option<TyName>, Vec<Ty>),
    /// `Box[r] T`: an owned allocation in region `r`.
    Boxed(String, Box<Ty>),
    /// `&T` or `&mut T`; optional declared origins (`&{v.data} T`, `&{v[i]} T`).
    Borrow(Mutability, Box<Ty>, Option<Vec<OriginPath>>),
    /// `Ref[r] T`: region-owned; reading through it performs `get⟨r⟩`.
    RRef(String, Box<Ty>),
    /// `Ptr[r] T`: a raw pointer into region `r` (systems.md §3.4); `copy`, never portable.
    Ptr(String, Box<Ty>),
    /// `Mem[r]`: one block of region `r`'s storage that an `alloc` handed out (decision
    /// 653); `linear` and portable, consumed by `free` or `mem_into_ptr`, a pointer at
    /// run time.
    Mem(String),
    /// Origins on the borrow identify the storage; only the element can name a region.
    Slice(Box<Ty>),
    /// `Gen[r] T`: generation-checked pool handle; dereferencing performs `get⟨r⟩` and `panic`.
    Gen(String, Box<Ty>),
    /// `Rc[r] T` or `Arc[r] T`: a reference-counted cell in region `r`, allocated and freed
    /// like a `Box[r] T`; reading through it performs `get⟨r⟩`. An `Arc`'s count is atomic, so
    /// it is portable when `T` is, and its payload is frozen (decision 775).
    Rc(Count, String, Box<Ty>),
    /// `Cont[T, k]`: a continuation that receives `T` (the captured op's result) and was captured
    /// by a clause of kind `k` (`linear` or `once`); only a `linear` one cannot be cancelled.
    Cont(Box<Ty>, Kind),
    /// `Queue[T, k]`: a linear queue of `Cont[T, k]`.
    Queue(Box<Ty>, Kind),
    /// Checker-internal: the type of `queue()`, a subtype of every `Queue[T, k]`; the expected
    /// type where it is used fixes its element.
    NewQueue,
    /// `Waker`: an opaque key naming one slot of a `Slots` table; plain data.
    Waker,
    /// `Fd`: an open descriptor, made by device ops and consumed only by `op_close` (R-Device);
    /// `linear` and portable.
    Fd,
    /// `Group`: a task group of one `Slots` table (R-Device clause 15), made by
    /// `slot_group(self.s)`; `linear` and portable, never `fix`, and placed only as an op
    /// argument or result or a handler field (R-Held clause 11).
    Group,
    /// `Atomic[T]`: an atomic cell of integer or boolean type `T` (systems.md §4.2, R-AtomicOrd).
    Atomic(Box<Ty>),
    /// `Mutex[T]`: a synchronised cell accessed through `Lock.with_lock` (systems.md §5.3, R-LockEnvelope).
    Mutex(Box<Ty>),
    /// `Slots[T, k]`: a continuation table of one handler instance (parked, ready, running).
    Slots(Box<Ty>, Kind),
    /// Checker-internal: the type of `slots[c]()`, a subtype of every `Slots[T, k]`.
    NewSlots,
    /// Checker-internal: a handler's answer type `R` (the type of its `with`s) where no clause
    /// fixes it, as its clauses and `finally`, checked once, see it: opaque, of the kinds its
    /// answer bound assumes (R-Bound).
    Answer(AnswerKind),
    /// A region owner, branded with the region it owns where a binder names it (`Pool[r;]`,
    /// `Arena[r]`): an owner local's, a parameter's that is or borrows one, a homed struct's
    /// owner field's (`home`), a handler's (`_`). One value of a branded type exists, so an
    /// owner place is written or lent only by typing (R-Owner). Unbranded (`None`) where no
    /// binder names it: a value just made, a call's result, a `Buf` slot, an unhomed field; a
    /// `let` binds it to a fresh region. A tracked or pool one carries its release list: the
    /// types stored with `alloc_ref` or `gen_new`, whose glue releasing it runs, with the
    /// owner's own region written `home` (R-RegionRef, R-GenCheck). Written `Tracked[r; T, …]`
    /// or `Pool[r; T, …]` (`Tracked[T, …]` unbranded); empty for `Arena`.
    Owner(RegionClass, Option<String>, Vec<Ty>),
    /// Second-class callback type (`FnTy`), boxed: it is the largest payload.
    Fn(Box<FnTy>),
    /// `Box[r] dyn fn[c̄](T̄) -> U` (`Shared`, Rust's `Fn`) or `Box[r] dyn mut fn[c̄](T̄) -> U`
    /// (`Mut`, Rust's `FnMut`): a first-class closure boxed in region `r` (R-Dyn). Its
    /// environment holds its captures by value; a `mut` one's body may write them, so a call
    /// needs the box itself or an `&mut` of it. Its capabilities are parameters, supplied at
    /// each call. `Borrows` (`dyn & fn`, `dyn mut & fn`) may capture `&` copies, `Owned` holds
    /// no borrow (R-Dyn clause 3). `rparams` are its region binders, each call's instantiation
    /// (R-Dyn clause 6); `limit` and `portable` are unused (`None`, `false`).
    Dyn(String, Mutability, DynHolds, Box<FnTy>),
    /// A type parameter of an enclosing `fn`, `struct`, `enum`, `effect` or `handler`.
    Param(String),
    /// Fixed-width integers (`i8`…`i64`, `isize`, `u8`…`u64`, `usize`; systems.md §1.1).
    Fixed(IntTy),
    /// IEEE 754 binary32 and binary64 (`f32`, `f64`; systems.md §1.7).
    Float(FloatTy),
    /// `Simd[n] T`: `n` lanes of fixed-width integer or float type `T`, each operation per lane
    /// the scalar one (systems.md §18, design decision 71).
    Simd(Len, Lane),
    /// `Mask[n] T`: one boolean per lane of a `Simd[n] T`, which only fixes its width.
    Mask(Len, Lane),
    /// `Array[n] T`: `n` values of `T` in place, as `copy`, `forget`, linear and portable as
    /// `T` (R-Array, systems.md §22).
    Array(Len, Box<Ty>),
}

/// A callback type with optional region binders, capability parameters, limit and
/// portability bound: `[for<r: region, …>] fn[a: Alloc[r], …](T, …) -> U [within B] [portable]`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FnTy {
    /// The region binders, `for<r: region, …>`.
    pub rparams: Vec<String>,
    pub caps: Vec<CapParam>,
    pub params: Vec<Ty>,
    pub ret: Ty,
    /// The declared limit, `within B` (R-Envelope).
    pub limit: Option<BoundExpr>,
    /// `portable`: the callback may be called on another thread (R-Spawn).
    pub portable: bool,
}

impl FnTy {
    /// `Ty::same_head` of two `fn` shapes: binders, arity and capability bounds, an `inside`
    /// list compared by the positions of the capabilities it names, which each type binds.
    fn same_head(&self, g: &FnTy) -> bool {
        let (ca, cb) = (&self.caps, &g.caps);
        self.rparams == g.rparams
            && self.params.len() == g.params.len()
            && ca.len() == cb.len()
            && ca.iter().zip(cb).all(|(x, y)| {
                x.effect == y.effect
                    && x.region == y.region
                    && x.bound.kinds == y.bound.kinds
                    && x.bound.attrs == y.bound.attrs
                    && x.bound.opt_in == y.bound.opt_in
                    && x.bound.row == y.bound.row
                    && self.inside_at(x) == g.inside_at(y)
                    && x.effect_args.len() == y.effect_args.len()
            })
    }

    /// The `inside` list of capability `c` of this type, each name as the position of the
    /// capability it names (`None` for `captures` or a name it does not bind), sorted.
    fn inside_at(&self, c: &CapParam) -> Vec<Option<usize>> {
        let mut at: Vec<Option<usize>> = (c.bound.inside.iter())
            .map(|i| match i {
                Inside::Name(n) => self.caps.iter().position(|d| d.name == *n),
                Inside::Captures => None,
            })
            .collect();
        at.sort_unstable();
        at
    }
}

/// A `Simd` lane type: a fixed-width integer or a float (systems.md §18.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Lane {
    Int(IntTy),
    Float(FloatTy),
}

impl Lane {
    /// The lane's scalar type.
    pub fn ty(self) -> Ty {
        match self {
            Lane::Int(it) => Ty::Fixed(it),
            Lane::Float(ft) => Ty::Float(ft),
        }
    }

    /// The lane type a scalar type is, if any (`Int` is not one: it is `i64` by name only).
    pub fn of(ty: &Ty) -> Option<Lane> {
        match ty {
            Ty::Fixed(it) => Some(Lane::Int(*it)),
            Ty::Float(ft) => Some(Lane::Float(*ft)),
            _ => None,
        }
    }

    pub fn bytes(self) -> u64 {
        u64::from(
            match self {
                Lane::Int(it) => it.bits(),
                Lane::Float(ft) => ft.bits(),
            } / 8,
        )
    }

    pub fn name(self) -> &'static str {
        match self {
            Lane::Int(it) => it.name(),
            Lane::Float(ft) => ft.name(),
        }
    }
}

/// The widest `Simd` in bytes (systems.md §18.1: a 512-bit register).
pub const SIMD_MAX_BYTES: u64 = 64;

/// Declared bounds on a type or region parameter (WP4/WP5, R-TypeBound):
/// `r: region`, or `T: <destr>? copy? portable? fix? owned? drops {c, …}?`.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeBoundDecl {
    pub sort: ParamSort,
    pub destr: Option<Destr>,
    pub copy: bool,
    pub portable: bool,
    pub fix: bool,
    /// `owned`: no value of the type holds a borrow, anywhere inside it (R-TypeBound clauses 3
    /// and 5; Rust's `T: 'static`).
    pub owned: bool,
    pub drops: Option<Vec<(String, Span)>>,
    /// `reflect [struct](B, …)`: a struct or enum whose every field type has a canonical
    /// handler of each trait effect `B` (R-Reflect); `struct` admits structs only.
    pub reflect: Option<ReflectBound>,
    /// `canon(E<τ̄>, …)`: `canon E<T, τ̄>` resolves for each (R-Canon clause 5).
    pub canon: Vec<CanonBound>,
    pub span: Option<Span>,
    /// Never written: the checker's mark on a code unit's parameter whose values the unit may
    /// hand an op declaring a `keep` parameter (`facts::kept_tparams`). That op's clause sees the
    /// type, so behind an `&` of one it may store the borrow it keeps into a `Mutex` payload
    /// (R-Store clause 5).
    pub kept: bool,
}

/// The trait effects a `reflect` bound names, and whether it admits structs only.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReflectBound {
    pub structs_only: bool,
    pub traits: Vec<(String, Span)>,
}

/// One trait a `canon(…)` bound names, with its arguments after `Self` as written: missing
/// trailing ones take the effect's defaults (`Checker::canon_bound_args`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonBound {
    pub effect: String,
    pub args: Vec<(Ty, Span)>,
    pub span: Span,
}

impl TypeBoundDecl {
    /// Whether a type parameter's bound writes anything (`T: copy`, not `T` alone).
    pub fn writes_type_bounds(&self) -> bool {
        self.destr.is_some()
            || self.copy
            || self.portable
            || self.fix
            || self.owned
            || self.drops.is_some()
            || self.reflect.is_some()
            || !self.canon.is_empty()
    }
}

/// What a declared parameter `<…>` ranges over: types, or regions (`r: region`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ParamSort {
    #[default]
    Type,
    Region,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeParam {
    pub name: String,
    pub bound: TypeBoundDecl,
    pub default: Option<(Ty, Span)>,
    pub span: Span,
}

impl TypeParam {
    /// The type parameters among `tps`, region parameters skipped: those type arguments fill.
    pub fn types(tps: &[TypeParam]) -> impl Iterator<Item = &TypeParam> + Clone {
        tps.iter().filter(|tp| tp.bound.sort == ParamSort::Type)
    }
}

/// How a type argument relates to the values of its type: read through them (`Co`), consumed
/// by them (`Contra`), or writable through a copy of them (`Inv`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variance {
    Co,
    Contra,
    Inv,
}

impl Variance {
    /// Whether `want` admits `got` at a position of this variance.
    pub fn admits(self, want: &Ty, got: &Ty) -> bool {
        match self {
            Variance::Co => want.same(got),
            Variance::Contra => got.same(want),
            Variance::Inv => want.equiv(got),
        }
    }

    /// The variance of a position of variance `inner` inside one of variance `self`.
    pub fn then(self, inner: Variance) -> Variance {
        match (self, inner) {
            (Variance::Inv, _) | (_, Variance::Inv) => Variance::Inv,
            (Variance::Co, v) => v,
            (Variance::Contra, Variance::Co) => Variance::Contra,
            (Variance::Contra, Variance::Contra) => Variance::Co,
        }
    }
}

/// A position a type constructor holds a type argument in (`Ty::args`). `variance` is W-Type's
/// table (core.md clauses 7–9): `Ty::same`, the checker's joins and every check of one argument
/// of a larger type (`Checker::expect_at`) take their direction from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Position {
    Boxed,
    RRef,
    Ptr,
    Slice,
    /// An inline array's element type (`Array[n] T`).
    Array,
    Borrow,
    Rc,
    Gen,
    Atomic,
    Mutex,
    Cont,
    Queue,
    Slots,
    /// A struct or enum type argument.
    Named,
    FnParam,
    FnResult,
    /// A type argument of a `fn` type's capability parameter's effect.
    FnCap,
}

impl Position {
    pub fn variance(self) -> Variance {
        use Position as P;
        match self {
            // Read through, never written through a copy: `Box` is unique, `&` and `Rc` read
            // only, and an owner behind `&mut` or `Ref` cannot be moved out (W-Move),
            // overwritten (W-ExplicitDrop) or allocated into, a `fn` value behind one cannot be
            // assigned (W-FnValue), and a queue behind one cannot be pushed into
            // (R-ContCapture).
            P::Boxed | P::RRef | P::Ptr | P::Slice | P::Array | P::Borrow | P::Rc | P::FnResult => {
                Variance::Co
            }
            // Consumed: what a `fn` is called with, a continuation resumed with.
            P::FnParam | P::Cont | P::Queue | P::Slots => Variance::Contra,
            // Written through a copy: `gen_set` swaps the owner in the slot every copy of the
            // handle reaches, a struct field may be such a slot (`Gen[home] T`), and an effect's
            // type argument is both passed to and returned from its ops.
            P::Gen | P::Atomic | P::Mutex | P::Named | P::FnCap => Variance::Inv,
        }
    }
}

impl Ty {
    /// The borrow whose origins a result type declares: the type itself (`&{v} T`), or the
    /// first borrow declaring them inside its type arguments (`Option<&{v} T>`); its mutability,
    /// pointee and origins. A value's origins are one set, so they are the result's.
    pub fn declared_borrow(&self) -> Option<(Mutability, &Ty, &[OriginPath])> {
        match self {
            Ty::Borrow(m, t, Some(d)) => Some((*m, t, d)),
            Ty::Named(_, _, args) => args.iter().find_map(Ty::declared_borrow),
            _ => None,
        }
    }
    /// The origins a result type declares (`declared_borrow`).
    pub fn declared_origins(&self) -> Option<&[OriginPath]> {
        self.declared_borrow().map(|(_, _, d)| d)
    }
    /// Whether the type's text ends in a `fn` type's: a `within` written after it would be that
    /// type's, so an item's limit after such a return type needs the type in parentheses.
    pub fn ends_in_fn(&self) -> bool {
        self.trailing_fn().is_some()
    }
    /// The `fn` type the type's text ends in (`ends_in_fn`), which a `within` or `portable`
    /// written after it reaches unless the type is parenthesised.
    pub fn trailing_fn(&self) -> Option<&FnTy> {
        match self {
            Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Borrow(_, t, _)
            | Ty::Array(_, t) => t.trailing_fn(),
            Ty::Dyn(_, _, _, f) => f.ret.trailing_fn(),
            Ty::Fn(g) => Some(g),
            Ty::Unit
            | Ty::Int
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(..)
            | Ty::Mask(..)
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Error
            | Ty::Param(_)
            | Ty::Named(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::NewQueue
            | Ty::Waker
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Atomic(_)
            | Ty::Mutex(_)
            | Ty::Slots(..)
            | Ty::NewSlots
            | Ty::Answer(_)
            | Ty::Owner(..) => None,
        }
    }
    /// Regions mentioned anywhere in the type.
    pub fn regions(&self, out: &mut Vec<String>) {
        match self {
            Ty::Boxed(r, t) | Ty::RRef(r, t) | Ty::Ptr(r, t) | Ty::Gen(r, t) | Ty::Rc(_, r, t) => {
                out.push(r.clone());
                t.regions(out);
            }
            Ty::Named(_, h, args) => {
                out.extend(h.iter().map(|h| h.to_string()));
                args.iter().for_each(|a| a.regions(out));
            }
            Ty::Borrow(_, t, _)
            | Ty::Atomic(t)
            | Ty::Mutex(t)
            | Ty::Cont(t, _)
            | Ty::Queue(t, _)
            | Ty::Slots(t, _)
            | Ty::Slice(t)
            | Ty::Array(_, t) => t.regions(out),
            Ty::Mem(r) => out.push(r.clone()),
            // A `fn` type's binders are its own; a box's region is outside them.
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
                if let Ty::Dyn(r, ..) = self {
                    out.push(r.clone());
                }
                let rps = &f.rparams;
                let mut inner = Vec::new();
                for c in &f.caps {
                    out.extend(c.region.iter().filter(|x| !rps.contains(x)).cloned());
                    c.effect_args
                        .iter()
                        .for_each(|(a, _)| a.regions(&mut inner));
                }
                f.params.iter().for_each(|p| p.regions(&mut inner));
                f.ret.regions(&mut inner);
                out.extend(inner.into_iter().filter(|x| !rps.contains(x)));
            }
            Ty::Owner(_, brand, ts) => {
                out.extend(brand.iter().cloned());
                let mut inner = Vec::new();
                ts.iter().for_each(|t| t.regions(&mut inner));
                out.extend(inner.into_iter().filter(|r| r != HOME));
            }
            scalar_ty!() | Ty::Param(_) => {}
        }
    }
    /// How many raw pointers name `foreign` (systems.md §3.4).
    pub fn foreign_pointers(&self) -> usize {
        let own = matches!(self, Ty::Ptr(r, _) if r == FOREIGN_REGION);
        usize::from(own) + self.children().map(Ty::foreign_pointers).sum::<usize>()
    }
    /// The regions a value of this type holds storage in itself: each pointer's, home's and
    /// `dyn` box's region, below no borrow (whose referent holds what it reaches), in no `fn`
    /// signature (whose regions are its arguments'), and not an owner's own brand, which moves
    /// with it (R-Owner clause 1).
    pub fn frame_regions(&self, out: &mut Vec<String>) {
        match self {
            Ty::Borrow(..) | Ty::Fn(_) => {}
            Ty::Dyn(r, ..) => out.push(r.clone()),
            Ty::Owner(..) => self.children().for_each(|t| t.frame_regions(out)),
            _ => {
                out.extend(self.own_region().map(str::to_string));
                self.children().for_each(|t| t.frame_regions(out));
            }
        }
    }
    /// The region at this level of a pointer, a home, an owner's brand or a `dyn` box's.
    fn own_region(&self) -> Option<&str> {
        match self {
            Ty::Named(_, h, _) => h.as_deref(),
            Ty::Owner(_, h, _) => h.as_deref(),
            Ty::Boxed(r, _)
            | Ty::RRef(r, _)
            | Ty::Ptr(r, _)
            | Ty::Gen(r, _)
            | Ty::Rc(_, r, _)
            | Ty::Mem(r)
            | Ty::Dyn(r, ..) => Some(r),
            _ => None,
        }
    }
    /// Each region `self` names at a position paired with the region `o`, of the same shape up
    /// to regions, has there, outermost first; below a type `stop` holds of, none.
    pub fn region_pairs<'a>(
        &'a self,
        o: &'a Ty,
        stop: &dyn Fn(&Ty) -> bool,
        out: &mut Vec<(&'a str, &'a str)>,
    ) {
        if stop(self) || !self.same_head_up_to_regions(o) {
            return;
        }
        if let (Some(a), Some(b)) = (self.own_region(), o.own_region()) {
            out.push((a, b));
        }
        for ((_, a), (_, b)) in self.args().zip(o.args()) {
            a.region_pairs(b, stop, out);
        }
    }
    /// `self` with each type directly inside it (`children`) mapped by `ty`, and each region at
    /// this level (a pointer's, a home, a brand, a capability's) by `reg`.
    fn map_children(&self, mut ty: impl FnMut(&Ty) -> Ty, reg: impl Fn(&str) -> String) -> Ty {
        let mut boxed = |t: &Ty| Box::new(ty(t));
        let fn_ty = |ft: &FnTy, ty: &mut dyn FnMut(&Ty) -> Ty| FnTy {
            rparams: ft.rparams.clone(),
            caps: (ft.caps.iter())
                .map(|c| CapParam {
                    region: c.region.as_deref().map(&reg),
                    ..c.map_effect_args(&mut *ty)
                })
                .collect(),
            params: ft.params.iter().map(&mut *ty).collect(),
            ret: ty(&ft.ret),
            limit: ft.limit.clone(),
            portable: ft.portable,
        };
        match self {
            Ty::Named(n, h, args) => Ty::Named(
                n.clone(),
                h.as_deref().map(&reg).map(TyName::from),
                args.iter().map(ty).collect(),
            ),
            Ty::Boxed(r, t) => Ty::Boxed(reg(r), boxed(t)),
            Ty::RRef(r, t) => Ty::RRef(reg(r), boxed(t)),
            Ty::Ptr(r, t) => Ty::Ptr(reg(r), boxed(t)),
            Ty::Mem(r) => Ty::Mem(reg(r)),
            Ty::Slice(t) => Ty::Slice(boxed(t)),
            Ty::Gen(r, t) => Ty::Gen(reg(r), boxed(t)),
            Ty::Borrow(m, t, origs) => Ty::Borrow(*m, boxed(t), origs.clone()),
            Ty::Rc(c, r, t) => Ty::Rc(*c, reg(r), boxed(t)),
            Ty::Atomic(t) => Ty::Atomic(boxed(t)),
            Ty::Mutex(t) => Ty::Mutex(boxed(t)),
            Ty::Cont(t, k) => Ty::Cont(boxed(t), *k),
            Ty::Queue(t, k) => Ty::Queue(boxed(t), *k),
            Ty::Slots(t, k) => Ty::Slots(boxed(t), *k),
            Ty::Array(n, t) => Ty::Array(n.clone(), boxed(t)),
            Ty::Fn(ft) => Ty::Fn(Box::new(fn_ty(ft, &mut ty))),
            Ty::Dyn(r, m, h, ft) => Ty::Dyn(reg(r), *m, *h, Box::new(fn_ty(ft, &mut ty))),
            Ty::Owner(c, brand, ts) => {
                Ty::Owner(*c, brand.as_deref().map(&reg), ts.iter().map(ty).collect())
            }
            scalar_ty!() | Ty::Param(_) => self.clone(),
        }
    }
    /// `self` with every `dyn` box type in it unmarked (R-Dyn clause 9): two types equal under
    /// it differ only in which boxes may hold borrows, which W-Type's message names.
    pub fn dyn_unmarked(&self) -> Ty {
        match self.map_children(Ty::dyn_unmarked, str::to_string) {
            Ty::Dyn(r, m, _, ft) => Ty::Dyn(r, m, DynHolds::Owned, ft),
            t => t,
        }
    }
    /// Whether a borrow in it writes what it borrows from (`&{v} T`).
    pub fn names_origins(&self) -> bool {
        matches!(self, Ty::Borrow(_, _, Some(_))) || self.children().any(Ty::names_origins)
    }
    /// `self` with no borrow in it saying what it borrows from.
    pub fn without_origins(&self) -> Ty {
        match self.map_children(Ty::without_origins, str::to_string) {
            Ty::Borrow(m, t, _) => Ty::Borrow(m, t, None),
            t => t,
        }
    }
    pub fn subst_region(&self, from: &str, to: &str) -> Ty {
        self.map_regions(&|r| if r == from { to } else { r }.to_string())
    }
    /// Renames every region at once; a `fn` type's binders stay.
    pub fn map_regions(&self, f: &dyn Fn(&str) -> String) -> Ty {
        match self {
            Ty::Fn(ft) | Ty::Dyn(_, _, _, ft) => {
                let rps = &ft.rparams;
                let inner = |r: &str| match rps.iter().any(|x| x == r) {
                    true => r.to_string(),
                    false => f(r),
                };
                let mut t = self.map_children(|t| t.map_regions(&inner), inner);
                if let (Ty::Dyn(r, ..), Ty::Dyn(to, ..)) = (self, &mut t) {
                    *to = f(r);
                }
                t
            }
            // The release list's `home` is the owner's own region, whatever it is called.
            Ty::Owner(..) => {
                let home = |r: &str| if r == HOME { HOME.into() } else { f(r) };
                self.map_children(|t| t.map_regions(&home), f)
            }
            _ => self.map_children(|t| t.map_regions(f), f),
        }
    }
    /// Every region `_` and every owner unbranded: what a type is at run time, where an effect
    /// instance's capabilities are found by it (core.md §8.14 A3/A4).
    pub fn erase_regions(&self) -> Ty {
        self.map_regions(&|_| AMBIENT.to_string()).unbranded()
    }
    /// Every struct and enum named without its type arguments and home: the declarations a type
    /// names, finitely many where its instances are not (an expansive cycle, W-Type clause 13).
    pub fn erase_args(&self) -> Ty {
        match self {
            Ty::Named(n, ..) => Ty::Named(n.clone(), None, Vec::new()),
            _ => self.map_children(Ty::erase_args, str::to_string),
        }
    }
    /// Every struct and enum renamed by `f` (its name kept where `f` gives none), arguments and
    /// homes kept: the type as the program wrote it, from the declarations' `as N` names.
    pub fn map_names(&self, f: &dyn Fn(&str) -> Option<String>) -> Ty {
        match self {
            Ty::Named(n, h, args) => Ty::Named(
                f(n).map_or_else(|| n.clone(), TyName::from),
                h.clone(),
                args.iter().map(|t| t.map_names(f)).collect(),
            ),
            _ => self.map_children(|t| t.map_names(f), str::to_string),
        }
    }
    /// Whether effect instance arguments `a` and `b` are the same up to their regions.
    pub fn same_up_to_regions(a: &[Ty], b: &[Ty]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.eq_up_to_regions(y))
    }
    /// `self.erase_regions() == o.erase_regions()`, copying only below a `fn` type, a `dyn` box
    /// or an owner, whose erasure keeps its binders or `home`.
    pub fn eq_up_to_regions(&self, o: &Ty) -> bool {
        match (self, o) {
            (Ty::Fn(_) | Ty::Dyn(..) | Ty::Owner(..), _) => {
                self.erase_regions() == o.erase_regions()
            }
            (Ty::Borrow(m, a, x), Ty::Borrow(n, b, y)) => m == n && x == y && a.eq_up_to_regions(b),
            _ => {
                self.same_head_up_to_regions(o)
                    && (self.args().zip(o.args())).all(|((_, a), (_, b))| a.eq_up_to_regions(b))
            }
        }
    }
    /// `self.erase_regions().same_head(&o.erase_regions())`, with the copies of `eq_up_to_regions`.
    pub fn same_head_up_to_regions(&self, o: &Ty) -> bool {
        match (self, o) {
            (Ty::Fn(_) | Ty::Dyn(..) | Ty::Owner(..), _) => {
                self.erase_regions().same_head(&o.erase_regions())
            }
            (Ty::Named(n, h, a), Ty::Named(m, g, b)) => {
                n == m && h.is_some() == g.is_some() && a.len() == b.len()
            }
            (Ty::Boxed(..), Ty::Boxed(..))
            | (Ty::RRef(..), Ty::RRef(..))
            | (Ty::Ptr(..), Ty::Ptr(..))
            | (Ty::Gen(..), Ty::Gen(..))
            | (Ty::Mem(_), Ty::Mem(_)) => true,
            (Ty::Rc(c, ..), Ty::Rc(d, ..)) => c == d,
            _ => self.same_head(o),
        }
    }
    /// Whether `self` admits `o`: structural, ignoring declared envelopes (checked by
    /// R-Envelope), callback `portable` bounds (checked by R-Spawn), and declared borrow origins
    /// (except a continuation's answer: see `cont_answer_origins`).
    /// Release lists are the base order, a list admitting every entry of the other; it lifts
    /// through every constructor by the variance of the position (`Position::variance`).
    pub fn same(&self, o: &Ty) -> bool {
        self.admits_at(o, false)
    }

    /// `same`, where `written` says a position above may be written through (`&mut`, `Ptr`):
    /// there an unbranded owner admits only itself and a brand is never forgotten, so a write
    /// through it stores only an owner of the place's own region and list (R-Owner).
    pub fn admits_at(&self, o: &Ty, written: bool) -> bool {
        if let (Ty::Owner(c, r, a), Ty::Owner(d, q, b)) = (self, o) {
            let covers = |a: &[Ty], b: &[Ty]| b.iter().all(|t| a.iter().any(|u| u.same(t)));
            return c == d
                && covers(a, b)
                && match (r, q) {
                    (None, None) if written => covers(b, a),
                    _ if r == q => true,
                    (None, Some(_)) => !written,
                    _ => false,
                };
        }
        let o = o.rebind_to(self);
        let written = written || self.writes_through();
        self.same_head(&o)
            && self.cont_answer_origins() == o.cont_answer_origins()
            && (self.args().zip(o.args())).all(|((p, x), (_, y))| match p.variance() {
                Variance::Co => x.admits_at(y, written),
                Variance::Contra => y.admits_at(x, written),
                Variance::Inv => x.equiv(y),
            })
    }

    /// Whether an owner this type points to may be written through it: `&mut` and `Ptr`. Not
    /// `Ref`: an owner carries a borrow, so no `&mut` reaches one in a `Ref`'s target and no
    /// store lands there (R-Store clause 2).
    pub fn writes_through(&self) -> bool {
        matches!(self, Ty::Borrow(Mutability::Mut, ..) | Ty::Ptr(..))
    }

    /// Whether a type parameter may stand for it: an unsized view is written behind a borrow
    /// alone (W-Type), so `&T` and `&Slice U` have no common instance (R-Canon clause 1).
    pub fn is_sized(&self) -> bool {
        !matches!(self, Ty::Slice(_))
    }

    pub fn u8_slice() -> Ty {
        Ty::Slice(Box::new(Ty::Fixed(IntTy::U8)))
    }

    pub fn byte_view(m: Mutability) -> Ty {
        Ty::Borrow(m, Box::new(Ty::u8_slice()), None)
    }

    pub fn is_byte_view(&self, m: Mutability) -> bool {
        matches!(self, Ty::Borrow(got, t, _) if *got == m
            && matches!(&**t, Ty::Slice(elem) if **elem == Ty::Fixed(IntTy::U8)))
    }

    /// Whether `Atomic[self]` is well formed (R-AtomicOrd clause 1): an integer, `Bool`, or a
    /// raw pointer `Ptr[r] T` (decision 2000; loading or storing a pointer dereferences nothing).
    pub fn atomic_elem(&self) -> bool {
        matches!(
            self,
            Ty::Int | Ty::Fixed(_) | Ty::Bool | Ty::Ptr(..) | Ty::Error
        )
    }

    /// The owner's brand (`Pool[r;]`), looking through borrows (`&mut Pool[r;]`).
    pub fn owner_brand(&self) -> Option<&str> {
        match self {
            Ty::Owner(_, r, _) => r.as_deref(),
            Ty::Borrow(_, t, _) => t.owner_brand(),
            _ => None,
        }
    }

    /// The regions a value of this type depends on: `regions`, except an owner's own brand,
    /// which moves with it (R-Owner clause 1).
    pub fn held_regions(&self, out: &mut Vec<String>) {
        match self {
            Ty::Owner(c, Some(_), ts) => Ty::Owner(*c, None, ts.clone()).regions(out),
            _ => self.regions(out),
        }
    }

    /// `self` with the owner it is or borrows (`Pool`, `&mut Pool`) branded `r`.
    pub fn branded(&self, r: &str) -> Ty {
        match self {
            Ty::Owner(c, _, ts) => Ty::Owner(*c, Some(r.to_string()), ts.clone()),
            Ty::Borrow(m, t, o) => Ty::Borrow(*m, Box::new(t.branded(r)), o.clone()),
            _ => self.clone(),
        }
    }

    /// `self` with every owner brand forgotten: what it is at run time, and what an owner is
    /// once moved into storage no binder names.
    pub fn unbranded(&self) -> Ty {
        match self {
            Ty::Owner(c, _, ts) => Ty::Owner(*c, None, ts.iter().map(Ty::unbranded).collect()),
            _ => self.with_args(self.args().map(|(_, t)| t.unbranded()).collect::<Vec<_>>()),
        }
    }

    /// `self` as a well-formed value type (`own`) or as a by-value part of another type (a
    /// `Mutex`'s, `Gen`'s, `Ref`'s, `Box`'s payload, an enum's, a `Buf`'s element, a type
    /// argument, a release list's entry): a brand names a binder's region only on the owner
    /// the value is (`own`) or one behind a borrow or `Ptr` (R-Owner). Every other brand is
    /// forgotten: an owner moved into storage no binder names is no binder's.
    pub fn stored_brands(&self, own: bool) -> std::borrow::Cow<'_, Ty> {
        use std::borrow::Cow;
        match self.stray_brand(own) {
            true => Cow::Owned(self.forget_stray_brands(own)),
            false => Cow::Borrowed(self),
        }
    }

    /// Whether `stored_brands` forgets a brand in `self`.
    fn stray_brand(&self, own: bool) -> bool {
        match self {
            Ty::Owner(_, r, ts) => (r.is_some() && !own) || ts.iter().any(|t| t.stray_brand(false)),
            _ => {
                let behind = matches!(self, Ty::Borrow(..) | Ty::Ptr(..));
                self.args().any(|(_, t)| t.stray_brand(behind))
            }
        }
    }

    fn forget_stray_brands(&self, own: bool) -> Ty {
        match self {
            Ty::Owner(c, r, ts) => Ty::Owner(
                *c,
                r.clone().filter(|_| own),
                ts.iter().map(|t| t.forget_stray_brands(false)).collect(),
            ),
            _ => {
                let behind = matches!(self, Ty::Borrow(..) | Ty::Ptr(..));
                let args = self.args().map(|(_, t)| t.forget_stray_brands(behind));
                self.with_args(args.collect::<Vec<_>>())
            }
        }
    }

    /// `self.same(o) && o.same(self)`, in one walk: below an invariant position every argument
    /// is invariant again (`Variance::then`), so both directions compare the same pairs, and a
    /// nested type costs time linear in its size, not exponential in its depth. Release lists
    /// and `fn` or `dyn` types whose region binders are renamed (`rebind_to`) are compared each way.
    pub fn equiv(&self, o: &Ty) -> bool {
        let renamed = matches!((self, o), (Ty::Fn(f), Ty::Fn(g)) | (Ty::Dyn(_, _, _, f), Ty::Dyn(_, _, _, g)) if f.rparams != g.rparams);
        if renamed || matches!((self, o), (Ty::Owner(..), Ty::Owner(..))) {
            return self.same(o) && o.same(self);
        }
        self.same_head(o)
            && self.cont_answer_origins() == o.cont_answer_origins()
            && (self.args().zip(o.args())).all(|((_, x), (_, y))| x.equiv(y))
    }

    /// The origins a continuation's answer declares (`Cont[&{x} T, k]`): resuming it hands back
    /// only values within them, so continuations that declare different origins are not one type.
    pub fn cont_answer_origins(&self) -> Option<&[OriginPath]> {
        match self {
            Ty::Cont(t, _) => match &**t {
                Ty::Borrow(_, _, Some(declared)) => Some(declared.as_slice()),
                _ => None,
            },
            _ => None,
        }
    }

    /// The type arguments of the outermost constructor, each with its position, in the order
    /// `with_args` rebuilds from. A release list is not here: it is the order's base.
    #[inline]
    pub fn args(&self) -> impl Iterator<Item = (Position, &Ty)> {
        use Position as P;
        let one = std::slice::from_ref::<Ty>;
        let (caps, at, ts, ret): (&[CapParam], _, &[Ty], &[Ty]) = match self {
            Ty::Boxed(_, t) => (&[], P::Boxed, one(t), &[]),
            Ty::RRef(_, t) => (&[], P::RRef, one(t), &[]),
            Ty::Ptr(_, t) => (&[], P::Ptr, one(t), &[]),
            Ty::Slice(t) => (&[], P::Slice, one(t), &[]),
            Ty::Array(_, t) => (&[], P::Array, one(t), &[]),
            Ty::Borrow(_, t, _) => (&[], P::Borrow, one(t), &[]),
            Ty::Rc(_, _, t) => (&[], P::Rc, one(t), &[]),
            Ty::Gen(_, t) => (&[], P::Gen, one(t), &[]),
            Ty::Atomic(t) => (&[], P::Atomic, one(t), &[]),
            Ty::Mutex(t) => (&[], P::Mutex, one(t), &[]),
            Ty::Cont(t, _) => (&[], P::Cont, one(t), &[]),
            Ty::Queue(t, _) => (&[], P::Queue, one(t), &[]),
            Ty::Slots(t, _) => (&[], P::Slots, one(t), &[]),
            Ty::Named(_, _, ts) => (&[], P::Named, ts, &[]),
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => (&f.caps, P::FnParam, &f.params, one(&f.ret)),
            // No arguments: the position is never read.
            scalar_ty!() | Ty::Param(_) | Ty::Owner(..) | Ty::Mem(_) => (&[], P::Named, &[], &[]),
        };
        (caps
            .iter()
            .flat_map(|c| c.effect_args.iter().map(|(t, _)| (P::FnCap, t))))
        .chain(ts.iter().map(move |t| (at, t)))
        .chain(ret.iter().map(|t| (P::FnResult, t)))
    }

    /// `self` with its type arguments replaced by `args`, in `args()`'s order.
    pub fn with_args(&self, args: impl IntoIterator<Item = Ty>) -> Ty {
        if let Ty::Owner(..) = self {
            return self.clone();
        }
        let mut args = args.into_iter();
        let next = |_: &Ty| args.next().expect("an argument for every position");
        self.map_children(next, |r| r.to_owned())
    }

    /// Every type written directly inside `self`: its arguments (`args`), then a release list.
    pub fn children(&self) -> impl Iterator<Item = &Ty> {
        let list = match self {
            Ty::Owner(_, _, ts) => ts.as_slice(),
            _ => &[],
        };
        self.args().map(|(_, t)| t).chain(list)
    }

    /// `children`, mutably.
    pub fn children_mut(&mut self) -> impl Iterator<Item = &mut Ty> {
        let one = std::slice::from_mut::<Ty>;
        let (caps, ts, ret): (&mut [CapParam], &mut [Ty], _) = match self {
            Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Borrow(_, t, _)
            | Ty::Rc(_, _, t)
            | Ty::Gen(_, t)
            | Ty::Atomic(t)
            | Ty::Mutex(t)
            | Ty::Cont(t, _)
            | Ty::Queue(t, _)
            | Ty::Slots(t, _)
            | Ty::Array(_, t) => (&mut [], one(t), None),
            Ty::Named(_, _, ts) | Ty::Owner(_, _, ts) => (&mut [], ts, None),
            Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
                let FnTy {
                    caps, params, ret, ..
                } = &mut **f;
                (caps, params, Some(ret))
            }
            scalar_ty!() | Ty::Param(_) | Ty::Mem(_) => (&mut [], &mut [], None),
        };
        (caps.iter_mut())
            .flat_map(|c| c.effect_args.iter_mut().map(|(t, _)| t))
            .chain(ts)
            .chain(ret)
    }

    /// Whether `self` and `o` have one constructor and agree on everything but their type
    /// arguments and what `same` ignores; `o`'s `fn` region binders renamed to `self`'s.
    pub fn same_head(&self, o: &Ty) -> bool {
        match (self, o) {
            (Ty::Boxed(r, _), Ty::Boxed(q, _))
            | (Ty::RRef(r, _), Ty::RRef(q, _))
            | (Ty::Ptr(r, _), Ty::Ptr(q, _))
            | (Ty::Gen(r, _), Ty::Gen(q, _)) => r == q,
            (Ty::Rc(c, r, _), Ty::Rc(d, q, _)) => c == d && r == q,
            (Ty::Borrow(m, ..), Ty::Borrow(n, ..)) => m == n,
            (Ty::Atomic(_), Ty::Atomic(_))
            | (Ty::Mutex(_), Ty::Mutex(_))
            | (Ty::Slice(_), Ty::Slice(_)) => true,
            (Ty::Cont(_, k), Ty::Cont(_, l))
            | (Ty::Queue(_, k), Ty::Queue(_, l))
            | (Ty::Slots(_, k), Ty::Slots(_, l)) => k == l,
            (Ty::Array(n, _), Ty::Array(m, _)) => n == m,
            (Ty::Named(n, h, a), Ty::Named(m, g, b)) => n == m && h == g && a.len() == b.len(),
            (Ty::Fn(f), Ty::Fn(g)) => f.same_head(g),
            (Ty::Dyn(r, m, h, f), Ty::Dyn(q, n, i, g)) => {
                r == q && m == n && h == i && f.same_head(g)
            }
            (a, b) => a == b,
        }
    }

    /// `self` with a `fn` or `dyn` type's region binders renamed to those of `to`, a type of the
    /// same constructor with as many: a binder's name is local to its type.
    pub fn rebind_to(&self, to: &Ty) -> std::borrow::Cow<'_, Ty> {
        use std::borrow::Cow;
        let (f, to) = match (self, to) {
            (Ty::Fn(f), Ty::Fn(to)) | (Ty::Dyn(_, _, _, f), Ty::Dyn(_, _, _, to)) => (f, to),
            _ => return Cow::Borrowed(self),
        };
        if to.rparams == f.rparams || to.rparams.len() != f.rparams.len() {
            return Cow::Borrowed(self);
        }
        let (rb, ra) = (&f.rparams, &to.rparams);
        let rsub = |reg: &str| {
            rb.iter()
                .position(|x| x == reg)
                .map_or_else(|| reg.to_string(), |i| ra[i].clone())
        };
        let mut t = self.map_children(|t| t.map_regions(&rsub), rsub);
        // A box's own region is outside its binders.
        if let (Ty::Dyn(r, ..), Ty::Dyn(to, ..)) = (self, &mut t) {
            to.clone_from(r);
        }
        if let Ty::Fn(g) | Ty::Dyn(_, _, _, g) = &mut t {
            g.rparams = ra.clone();
        }
        Cow::Owned(t)
    }

    /// Substitutes type parameters according to `subst` (`subst_for`).
    pub fn subst_ty<S: AsRef<str>>(&self, subst: &[(S, Ty)]) -> Ty {
        if subst.is_empty() {
            return self.clone();
        }
        if subst.len() <= SubstIndex::SCAN {
            return self
                .subst_with(&|n| subst.iter().find(|(k, _)| k.as_ref() == n).map(|(_, v)| v));
        }
        // Past a few pairs, each name's first pair through a map, not a scan per name.
        let mut m = std::collections::HashMap::with_capacity(subst.len());
        for (i, (k, _)) in subst.iter().enumerate() {
            m.entry(k.as_ref()).or_insert(i);
        }
        self.subst_with(&|n| m.get(n).map(|&i| &subst[i].1))
    }

    /// `subst_ty` under `subst`'s pairs, found by name.
    pub fn subst_indexed(&self, subst: &SubstIndex<'_>) -> Ty {
        match &subst.by_name {
            None => self.subst_ty(subst.pairs),
            Some(m) => self.subst_with(&|n| m.get(n).map(|&i| &subst.pairs[i].1)),
        }
    }

    fn subst_with<'a>(&self, lookup: &impl Fn(&str) -> Option<&'a Ty>) -> Ty {
        let hit = |n: &str| lookup(n).map_or_else(|| self.clone(), Ty::clone);
        match self {
            Ty::Param(n) => hit(n),
            // A bare name is a type parameter until `fill_homes` makes it a `Param`.
            Ty::Named(n, None, args) if args.is_empty() => hit(n),
            _ => self.map_children(|t| t.subst_with(lookup), |r| r.to_owned()),
        }
    }
}

/// A substitution (`subst_for`) to apply to many types: past a few pairs, each name's first
/// pair is found through a map instead of a scan per name.
pub struct SubstIndex<'a> {
    pairs: &'a [(String, Ty)],
    by_name: Option<std::collections::HashMap<&'a str, usize>>,
}

impl<'a> SubstIndex<'a> {
    /// Up to this many pairs are scanned.
    const SCAN: usize = 8;

    pub fn new(pairs: &'a [(String, Ty)]) -> Self {
        let by_name = (pairs.len() > Self::SCAN).then(|| {
            let mut m = std::collections::HashMap::with_capacity(pairs.len());
            for (i, (k, _)) in pairs.iter().enumerate() {
                m.entry(k.as_str()).or_insert(i);
            }
            m
        });
        SubstIndex { pairs, by_name }
    }
}

/// The substitution of type arguments `args` for the type parameters among `tparams` (region
/// parameters skipped), for `Ty::subst_ty`.
pub fn subst_for(tparams: &[TypeParam], args: &[Ty]) -> Vec<(String, Ty)> {
    TypeParam::types(tparams)
        .zip(args)
        .map(|(tp, a)| (tp.name.clone(), a.clone()))
        .collect()
}

/// Appends the defaults of the trailing type parameters `args` leaves out, up to the first
/// without one, each with the arguments before it substituted for the parameters it names.
pub fn fill_type_defaults(tparams: &[TypeParam], args: &mut Vec<Ty>) {
    let mut missing = TypeParam::types(tparams).skip(args.len()).peekable();
    if missing.peek().is_none_or(|tp| tp.default.is_none()) {
        return;
    }
    let mut sub: Vec<(&str, Ty)> = (TypeParam::types(tparams).zip(args.iter()))
        .map(|(tp, a)| (tp.name.as_str(), a.clone()))
        .collect();
    for tp in missing {
        let Some((dflt, _)) = &tp.default else { break };
        let t = dflt.subst_ty(&sub);
        sub.push((&tp.name, t.clone()));
        args.push(t);
    }
}

/// An effect instance as the checker keys it: `Cell<Int>`, or `Alloc` with no arguments.
pub fn fmt_effect(name: &str, args: &[Ty]) -> String {
    EffectInst(name, args).to_string()
}

pub(super) struct EffectInst<'a>(&'a str, &'a [Ty]);

impl fmt::Display for EffectInst<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Name::plain(self.0).fmt(f)?;
        if !self.1.is_empty() {
            emit!(f; "<", Commas(self.1), ">")?;
        }
        Ok(())
    }
}

impl fmt::Display for FactTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = self.path.is_empty();
        if !first {
            Dotted(&self.path).fmt(f)?;
        }
        for c in &self.consts {
            let sign = match (first, c.sign) {
                (true, Sign::Plus) => "",
                (true, Sign::Minus) => "-",
                (false, Sign::Plus) => " + ",
                (false, Sign::Minus) => " - ",
            };
            emit!(f; sign, Name::plain(&c.name))?;
            first = false;
        }
        match self.offset {
            n if first => write!(f, "{n}"),
            0 => Ok(()),
            n if n > 0 => write!(f, " + {n}"),
            n => write!(f, " - {}", n.unsigned_abs()),
        }
    }
}

impl fmt::Display for OriginPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Dotted(&self.path).fmt(f)?;
        let Some((lo, hi)) = &self.range else {
            return Ok(());
        };
        if hi.path == lo.path && hi.consts == lo.consts && hi.offset == lo.offset + 1 {
            emit!(f; "[", lo, "]")
        } else {
            emit!(f; "[", lo, "..", hi, "]")
        }
    }
}

/// A type as Core W writes it: under `{:#}` source text, each name raw where the bare word
/// would be read as something else.
impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Name as N;
        match self {
            Ty::Unit => f.write_str("Unit"),
            Ty::Int => f.write_str("Int"),
            Ty::Fixed(it) => f.write_str(it.name()),
            Ty::Float(ft) => f.write_str(ft.name()),
            Ty::Bool => f.write_str("Bool"),
            Ty::Char => f.write_str("char"),
            Ty::Str => f.write_str("Str"),
            Ty::Never => f.write_str("!"),
            Ty::Error => f.write_str("{error}"),
            Ty::Param(n) => N::ty(n, None).fmt(f),
            Ty::Named(n, h, args) => {
                let next = match (args.is_empty(), h) {
                    (false, _) => Some('<'),
                    (true, Some(_)) => Some('['),
                    (true, None) => None,
                };
                N::ty(n, next).fmt(f)?;
                if !args.is_empty() {
                    emit!(f; "<", Commas(args), ">")?;
                }
                if let Some(h) = h {
                    emit!(f; "[", N::plain(h), "]")?;
                }
                Ok(())
            }
            Ty::Boxed(r, t) => emit!(f; "Box[", N::plain(r), "] ", t),
            Ty::Borrow(m, t, origs) => {
                f.write_str(m.prefix())?;
                if let Some(os) = origs {
                    emit!(f; "{", Commas(os), "} ")?;
                }
                // `&mut` is the exclusive borrow, not a shared one of a type `mut`.
                let swallowed = !m.is_mut() && origs.is_none() && t.is_named("mut");
                if swallowed && f.alternate() {
                    f.write_str(RAW)?;
                }
                t.fmt(f)
            }
            Ty::RRef(r, t) => emit!(f; "Ref[", N::plain(r), "] ", t),
            Ty::Ptr(r, t) => emit!(f; "Ptr[", N::plain(r), "] ", t),
            Ty::Mem(r) => emit!(f; "Mem[", N::plain(r), "]"),
            Ty::Slice(t) => emit!(f; "Slice ", t),
            Ty::Gen(r, t) => emit!(f; "Gen[", N::plain(r), "] ", t),
            Ty::Rc(c, r, t) => emit!(f; c.type_name(), "[", N::plain(r), "] ", t),
            Ty::Cont(t, k) => emit!(f; "Cont[", t, ", ", k, "]"),
            Ty::Queue(t, k) => emit!(f; "Queue[", t, ", ", k, "]"),
            Ty::NewQueue => f.write_str("Queue[?, ?]"),
            Ty::Waker => f.write_str("Waker"),
            Ty::Fd => f.write_str("Fd"),
            Ty::Group => f.write_str("Group"),
            Ty::Atomic(t) => emit!(f; "Atomic[", t, "]"),
            Ty::Simd(n, lane) => emit!(f; "Simd[", n, "] ", lane.name()),
            Ty::Mask(n, lane) => emit!(f; "Mask[", n, "] ", lane.name()),
            Ty::Array(n, t) => emit!(f; "Array[", n, "] ", t),
            Ty::Mutex(t) => emit!(f; "Mutex[", t, "]"),
            Ty::Slots(t, k) => emit!(f; "Slots[", t, ", ", k, "]"),
            Ty::NewSlots => f.write_str("Slots[?, ?]"),
            Ty::Answer(_) => f.write_str("R"),
            Ty::Owner(c, None, ts) if ts.is_empty() => write!(f, "{c}"),
            Ty::Owner(c, None, ts) => emit!(f; c, "[", Commas(ts), "]"),
            Ty::Owner(RegionClass::Arena, Some(r), _) => emit!(f; "Arena[", N::plain(r), "]"),
            Ty::Owner(c, Some(r), ts) if ts.is_empty() => emit!(f; c, "[", N::plain(r), ";]"),
            Ty::Owner(c, Some(r), ts) => emit!(f; c, "[", N::plain(r), "; ", Commas(ts), "]"),
            Ty::Fn(ft) => ft.fmt(f),
            Ty::Dyn(r, m, h, ft) => {
                let mutable = if m.is_mut() { "mut " } else { "" };
                emit!(f; "Box[", N::plain(r), "] dyn ", mutable, h.marker(), ft)
            }
        }
    }
}

impl Ty {
    /// Whether it is a type a program names `name` (no built-in one, whatever its spelling).
    pub(crate) fn is_named(&self, name: &str) -> bool {
        match self {
            Ty::Param(n) => n == name,
            Ty::Named(n, _, _) => n.as_str() == name,
            _ => false,
        }
    }
}

/// The region binder a boxed closure type's `n`th parameter elides (`&[T]` in a surface
/// `Box<dyn Fn…>`, Rust's `for<'a>`): a name no program writes, `__r<n>`.
pub fn elided_region(n: usize) -> String {
    format!("__r{n}")
}

/// The parameter number of an `elided_region` binder named `r`.
fn elided_arg(r: &str) -> Option<&str> {
    // A checker's fresh identity of the binder is `__r<n>#<k>` (`RegionId::fresh`).
    let r = r.split_once('#').map_or(r, |(name, _)| name);
    (r.strip_prefix("__r")).filter(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// A type as a surface program writes it (surface.md §4): `Box<T>` for `Box[_] T`, `T in r`
/// for a region `r` other than the ambient `_`, `[T; n]` for `Array[n] T`, angle brackets for
/// the bracketed built-ins, a `fn` type's capabilities as its row. A diagnostic of an
/// elaborated program quotes its types so (`syntax::rename`).
pub struct SurfaceTy<'a>(pub &'a Ty);

/// As `SurfaceTy`, every region written, the ambient one as `in _` and an owner's as `in r`:
/// how a message tells apart two types whose `SurfaceTy` texts are alike.
pub struct SurfaceTyRegions<'a>(pub &'a Ty);

/// As `SurfaceTy`, `Ty::Error` written `_`: a type inference had not settled when its body's
/// elaboration failed (`surface::PartialTypes`), as an editor shows it.
pub struct SurfaceTyPartial<'a>(pub &'a Ty);

/// Which of the surface spellings `surface_fmt` writes.
#[derive(Clone, Copy)]
enum Spelling {
    Plain,
    Regions,
    Partial,
}

impl fmt::Display for SurfaceTy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        surface_fmt(self.0, Spelling::Plain, f)
    }
}

impl fmt::Display for SurfaceTyRegions<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        surface_fmt(self.0, Spelling::Regions, f)
    }
}

impl fmt::Display for SurfaceTyPartial<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        surface_fmt(self.0, Spelling::Partial, f)
    }
}

fn surface_fmt(ty: &Ty, spelling: Spelling, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let regions = matches!(spelling, Spelling::Regions);
    let s = |t: &Ty| spelled(t, spelling);
    // A `fn` type's parameters and result are written without their regions in either spelling.
    let in_fn = match spelling {
        Spelling::Partial => Spelling::Partial,
        Spelling::Plain | Spelling::Regions => Spelling::Plain,
    };
    let all = |ts: &[Ty]| ts.iter().map(s).collect::<Vec<_>>().join(", ");
    let region = |f: &mut fmt::Formatter<'_>, r: &str| match (r, elided_arg(r)) {
        (AMBIENT, _) if !regions => Ok(()),
        (_, Some(n)) => write!(f, " in the region of argument {n}"),
        (r, None) => write!(f, " in {r}"),
    };
    match ty {
        Ty::Named(n, h, args) => {
            f.write_str(n)?;
            if !args.is_empty() {
                write!(f, "<{}>", all(args))?;
            }
            h.as_deref().map_or(Ok(()), |h| region(f, h))
        }
        Ty::Boxed(r, t) => {
            write!(f, "Box<{}>", s(t))?;
            region(f, r)
        }
        Ty::Borrow(m, t, origs) => {
            f.write_str(m.prefix())?;
            if let Some(os) = origs {
                write!(f, "{{{}}} ", Commas(os))?;
            }
            f.write_str(&s(t))
        }
        Ty::Slice(t) => write!(f, "[{}]", s(t)),
        Ty::RRef(r, t) | Ty::Ptr(r, t) | Ty::Gen(r, t) => {
            let head = match ty {
                Ty::RRef(..) => "Ref",
                Ty::Ptr(..) => "Ptr",
                _ => "Gen",
            };
            write!(f, "{head}<{}>", s(t))?;
            region(f, r)
        }
        Ty::Rc(c, r, t) => {
            write!(f, "{}<{}>", c.type_name(), s(t))?;
            region(f, r)
        }
        Ty::Mem(r) => {
            f.write_str("Mem")?;
            region(f, r)
        }
        Ty::Cont(t, k) => write!(f, "Cont<{}, {k}>", s(t)),
        Ty::Queue(t, k) => write!(f, "Queue<{}, {k}>", s(t)),
        Ty::NewQueue => f.write_str("Queue<_, _>"),
        Ty::Slots(t, k) => write!(f, "Slots<{}, {k}>", s(t)),
        Ty::NewSlots => f.write_str("Slots<_, _>"),
        Ty::Atomic(t) => write!(f, "Atomic<{}>", s(t)),
        Ty::Mutex(t) => write!(f, "Mutex<{}>", s(t)),
        Ty::Array(n, t) => write!(f, "[{}; {n}]", s(t)),
        Ty::Simd(n, lane) => write!(f, "Simd<{}, {n}>", lane.name()),
        Ty::Mask(n, lane) => write!(f, "Mask<{}, {n}>", lane.name()),
        Ty::Owner(c, r, ts) => {
            write!(f, "{c}")?;
            if !ts.is_empty() {
                write!(f, "<{}>", all(ts))?;
            }
            match r {
                Some(r) if regions => write!(f, " in {r}"),
                _ => Ok(()),
            }
        }
        Ty::Fn(ft) => fmt::Display::fmt(&SurfaceFn(ft, None, in_fn), f),
        Ty::Dyn(r, m, h, ft) => {
            let kind = match m {
                Mutability::Shared => "Fn",
                Mutability::Mut => "FnMut",
            };
            let marker = match h {
                DynHolds::Owned => "",
                DynHolds::Borrows => " + &",
            };
            write!(f, "Box<dyn {}{marker}>", SurfaceFn(ft, Some(kind), in_fn))?;
            region(f, r)
        }
        Ty::Error if matches!(spelling, Spelling::Partial) => f.write_str("_"),
        Ty::Unit
        | Ty::Int
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Bool
        | Ty::Char
        | Ty::Str
        | Ty::Never
        | Ty::Error
        | Ty::Param(_)
        | Ty::Waker
        | Ty::Fd
        | Ty::Group
        | Ty::Answer(_) => fmt::Display::fmt(ty, f),
    }
}

fn spelled(t: &Ty, spelling: Spelling) -> String {
    match spelling {
        Spelling::Plain => SurfaceTy(t).to_string(),
        Spelling::Regions => SurfaceTyRegions(t).to_string(),
        Spelling::Partial => SurfaceTyPartial(t).to_string(),
    }
}

/// The `fn` type surface text of `t` ends in: `t`'s own, or a borrowed one's (`&fn() -> T`).
fn surface_trailing_fn(t: &Ty) -> Option<&FnTy> {
    match t {
        Ty::Fn(g) => Some(g),
        Ty::Borrow(_, t, _) => surface_trailing_fn(t),
        _ => None,
    }
}

/// A `fn` type as the surface writes it: `fn(T) -> U within L portable with Alloc`, or a boxed
/// closure's `Fn(T) -> U with Alloc` (`dyn` the `Fn` or `FnMut` it is), its types spelled so.
/// A result ending in a `fn` type is parenthesised where that type would take what this one
/// writes first after it: a limit, unless it wrote a limit, `portable` or a row; `portable`,
/// always (a row's last atom takes it); a row, unless it wrote one.
struct SurfaceFn<'a>(&'a FnTy, Option<&'static str>, Spelling);

impl fmt::Display for SurfaceFn<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let FnTy {
            rparams,
            caps,
            params,
            ret,
            limit,
            portable,
        } = self.0;
        // Binders the surface elided (`&[T]` in a `Box<dyn Fn…>`) are written as it wrote them.
        let written: Vec<&str> = (rparams.iter())
            .filter(|r| elided_arg(r).is_none())
            .map(String::as_str)
            .collect();
        if !written.is_empty() {
            write!(f, "for<{}> ", written.join(", "))?;
        }
        let unelide = |t: &Ty| match rparams.len() == written.len() {
            true => spelled(t, self.2),
            false => spelled(
                &t.map_regions(&|r| match elided_arg(r) {
                    Some(_) if rparams.iter().any(|p| p == r) => AMBIENT.to_string(),
                    _ => r.to_string(),
                }),
                self.2,
            ),
        };
        let params: Vec<String> = params.iter().map(unelide).collect();
        write!(f, "{}({})", self.1.unwrap_or("fn"), params.join(", "))?;
        if *ret != Ty::Unit {
            // What this type writes first after its result, which an open slot of the `fn`
            // type that result ends in would take.
            let parens = surface_trailing_fn(ret).is_some_and(|g| {
                if limit.is_some() {
                    g.limit.is_none() && !g.portable && g.caps.is_empty()
                } else {
                    *portable || (!caps.is_empty() && g.caps.is_empty())
                }
            });
            match parens {
                true => write!(f, " -> ({})", unelide(ret))?,
                false => write!(f, " -> {}", unelide(ret))?,
            }
        }
        if let Some(l) = limit {
            write!(f, " within {l}")?;
        }
        if *portable {
            f.write_str(" portable")?;
        }
        for (i, c) in caps.iter().enumerate() {
            f.write_str(if i == 0 { " with " } else { ", " })?;
            let args = c.effect_args.iter().map(|(t, _)| t);
            atom_fmt(&c.effect, args, c.region.as_deref(), self.2, f)?;
        }
        Ok(())
    }
}

/// A capability's effect instance as a row atom writes it (surface.md §3): `Throw<Box<Int>>`,
/// `Alloc in r`; the effect, its arguments and the region it serves.
pub struct SurfaceAtom<'a, I>(pub &'a str, pub I, pub Option<&'a str>);

impl<'a, I: Iterator<Item = &'a Ty> + Clone> fmt::Display for SurfaceAtom<'a, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let SurfaceAtom(effect, args, region) = self;
        atom_fmt(effect, args.clone(), *region, Spelling::Plain, f)
    }
}

fn atom_fmt<'a>(
    effect: &str,
    args: impl Iterator<Item = &'a Ty>,
    region: Option<&str>,
    spelling: Spelling,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    f.write_str(effect)?;
    let args: Vec<String> = args.map(|t| spelled(t, spelling)).collect();
    if !args.is_empty() {
        write!(f, "<{}>", args.join(", "))?;
    }
    match region.filter(|r| *r != AMBIENT) {
        Some(r) => write!(f, " in {r}"),
        None => Ok(()),
    }
}

/// A Core W `fn` type, `fn[c̄](τ̄) -> τ [within B] [portable]`. Its result is parenthesised when
/// the `fn` type it ends in would take what this one writes after it: a limit, while that type
/// writes neither a limit nor `portable` (its slot is open); `portable` alone, while that type
/// writes no `portable`.
impl fmt::Display for FnTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let FnTy {
            rparams: rps,
            caps,
            params: ps,
            ret: r,
            limit,
            portable: port,
        } = self;
        if !rps.is_empty() {
            f.write_str("for<")?;
            for (i, rp) in rps.iter().enumerate() {
                let sep = if i > 0 { ", " } else { "" };
                emit!(f; sep, Name::plain(rp), ": region")?;
            }
            f.write_str("> ")?;
        }
        f.write_str("fn")?;
        if !caps.is_empty() {
            emit!(f; "[", Commas(caps), "]")?;
        }
        let parens = r.trailing_fn().is_some_and(|g| match limit {
            Some(_) => g.limit.is_none() && !g.portable,
            None => *port && !g.portable,
        });
        match parens {
            true => emit!(f; "(", Commas(ps), ") -> (", r, ")")?,
            false => emit!(f; "(", Commas(ps), ") -> ", r)?,
        }
        if let Some(b) = limit {
            emit!(f; " within ", b)?;
        }
        if *port {
            f.write_str(" portable")?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Param {
    pub name: String,
    pub ty: Ty,
    /// `held`: an op parameter of `fn` type its clause may keep past the perform through
    /// `task(f)` only, or `task_in(g, f)` where it is `held(g)` (R-Held). Written only in effect
    /// declarations.
    pub held: bool,
    /// `held(g)`: the op's parameter `g: &Group` whose group a `held` parameter's task joins
    /// (R-Held clause 11); `None` for a plain `held` one and any other parameter.
    pub group: Option<String>,
    /// `keep`: a borrow op parameter its clause may store past the perform (through another
    /// parameter); without it a clause stores nothing it borrows (R-HandOut clause 4). Written
    /// only in effect declarations.
    pub keep: bool,
    /// `mut`: a handler field its clauses and `finally` may write (R-SharedState). Written only
    /// on handler fields.
    pub mutable: bool,
    /// `out`: a `&out T` parameter, `ty` = `&mut T`; the checker requires it initialised on every path before return (R-Init).
    pub out: bool,
    /// `name: ty`.
    pub span: Span,
    pub ty_span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CapParam {
    pub name: String,
    pub effect: String,
    /// The region a region-serving capability (`Alloc[r]`, `Free[r]`) serves; `None` when unwritten.
    pub region: Option<String>,
    /// What a supplied capability must satisfy (R-Bound); written only on a function's
    /// capability parameters.
    pub bound: BoundDecl,
    pub span: Span,
    /// The written binder name (`c` in `c: Admit`); `None` for a bare row atom.
    pub binder: Option<Span>,
    pub effect_args: Vec<(Ty, Span)>,
    /// `reserve c: E`: a `pub fn`'s capability its code need not use yet, which its interface
    /// carries with the facts a use could add (R-UnusedCap clauses 4–5).
    pub reserve: bool,
}

impl CapParam {
    /// Whether a `pub` function's signature leaves to inference whether the `Panic` supplied for
    /// `self` must halt (R-Bound clause 4): it declares no kind, and its interface entry says.
    pub fn infers_halt(&self) -> bool {
        self.effect == "Panic" && self.bound.kinds.is_empty()
    }

    /// `self` with each effect argument mapped by `f`.
    pub fn map_effect_args(&self, mut f: impl FnMut(&Ty) -> Ty) -> CapParam {
        CapParam {
            name: self.name.clone(),
            effect: self.effect.clone(),
            region: self.region.clone(),
            bound: self.bound.clone(),
            span: self.span,
            binder: self.binder,
            effect_args: (self.effect_args.iter()).map(|(t, s)| (f(t), *s)).collect(),
            reserve: self.reserve,
        }
    }
}

/// `c: E {op: k} attrs row {…}`, a capability parameter as written in source.
impl fmt::Display for CapParam {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.reserve {
            f.write_str("reserve ")?;
        }
        emit!(f; Name::plain(&self.name), ": ", Name::plain(&self.effect))?;
        if !self.effect_args.is_empty() {
            f.write_str("<")?;
            for (i, (t, _)) in self.effect_args.iter().enumerate() {
                let sep = if i > 0 { ", " } else { "" };
                emit!(f; sep, t)?;
            }
            f.write_str(">")?;
        }
        if let Some(r) = &self.region {
            emit!(f; "[", Name::plain(r), "]")?;
        }
        self.bound.fmt(f)
    }
}

/// `path ± C₁ ± C₂ … ± offset`: a parameter, or an integer field read through struct fields from
/// one (`v.len`, `v.a.b`), plus a constant part, a literal and signed `const`s (`i + N`,
/// `b.len - HEADER`, `N - M + 1`; W-Const clause 3); `path` empty for a constant alone.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FactTerm {
    pub path: Vec<String>,
    /// The written integer, added to the rest.
    pub offset: i128,
    /// The `const`s the term adds or subtracts, in written order.
    pub consts: Vec<FactConst>,
}

/// Whether a fact term adds or subtracts its `const`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sign {
    Plus,
    Minus,
}

impl Sign {
    pub fn apply(self, v: i128) -> i128 {
        match self {
            Sign::Plus => v,
            Sign::Minus => -v,
        }
    }

    /// The sign of `self` times `other`.
    pub fn times(self, other: Sign) -> Sign {
        if self == other {
            Sign::Plus
        } else {
            Sign::Minus
        }
    }
}

/// A `const` a fact term reads, with the value `fill_values` wrote in.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FactConst {
    pub sign: Sign,
    pub name: Arc<str>,
    pub value: Option<i128>,
}

impl FactTerm {
    /// What the term adds to `path`'s value (all of it for a constant): `offset` plus each
    /// `const`'s signed value; `None` while a `const` has none (R-Comptime clause 2). Exact: each
    /// value is a 64-bit integer type's, so no sum a source can write leaves `i128`, and one that
    /// did would be `None`, a term no fact is proved of, never a wrapped value.
    pub fn constant(&self) -> Option<i128> {
        (self.consts.iter()).try_fold(self.offset, |k, c| k.checked_add(c.sign.apply(c.value?)))
    }

    /// The term with its `const`s replaced by their values, as an interface writes it: a
    /// dependent reads the number, which no renaming or numbering of a `const` changes.
    pub fn folded(&self) -> FactTerm {
        match self.constant() {
            Some(offset) if !self.consts.is_empty() => FactTerm {
                path: self.path.clone(),
                offset,
                consts: Vec::new(),
            },
            _ => self.clone(),
        }
    }
}

/// A declared origin of a returned borrow: a parameter and fields (`v.data`), optionally an
/// element range of the buffer it names (`v[i]` is `[i, i + 1)`, `v[lo..hi]`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OriginPath {
    pub path: Vec<String>,
    pub range: Option<(FactTerm, FactTerm)>,
}

/// A type holds spans only in its `fn` capabilities; the rest is its children's.
impl SpansMut for Ty {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        if let Ty::Fn(fty) | Ty::Dyn(_, _, _, fty) = self {
            let FnTy {
                rparams: _,
                caps,
                params,
                ret,
                limit: _,
                portable: _,
            } = &mut **fty;
            caps.spans_mut(f);
            params.spans_mut(f);
            ret.spans_mut(f);
        } else {
            self.children_mut().for_each(|t| t.spans_mut(f));
        }
    }
}

impl SpansMut for CapParam {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let CapParam {
            name: _,
            effect: _,
            region: _,
            bound,
            span,
            binder,
            effect_args,
            reserve: _,
        } = self;
        let BoundDecl {
            kinds: _,
            attrs: _,
            opt_in: _,
            row: _,
            inside: _,
            span: bound_span,
        } = bound;
        bound_span.spans_mut(f);
        span.spans_mut(f);
        binder.spans_mut(f);
        effect_args.spans_mut(f);
    }
}

impl SpansMut for TypeParam {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let TypeParam {
            name: _,
            bound,
            default,
            span,
        } = self;
        let TypeBoundDecl {
            sort: _,
            destr: _,
            copy: _,
            portable: _,
            fix: _,
            owned: _,
            drops,
            reflect,
            canon,
            span: bound_span,
            kept: _,
        } = bound;
        drops.spans_mut(f);
        if let Some(ReflectBound {
            structs_only: _,
            traits,
        }) = reflect
        {
            traits.spans_mut(f);
        }
        canon.spans_mut(f);
        bound_span.spans_mut(f);
        default.spans_mut(f);
        span.spans_mut(f);
    }
}

impl SpansMut for CanonBound {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let CanonBound {
            effect: _,
            args,
            span,
        } = self;
        args.spans_mut(f);
        span.spans_mut(f);
    }
}

impl SpansMut for Param {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let Param {
            name: _,
            ty,
            held: _,
            keep: _,
            group: _,
            mutable: _,
            out: _,
            span,
            ty_span,
        } = self;
        ty.spans_mut(f);
        span.spans_mut(f);
        ty_span.spans_mut(f);
    }
}
