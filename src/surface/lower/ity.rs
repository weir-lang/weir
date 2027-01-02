//! Inference types and unification variables (surface.md §8).

use std::collections::HashMap;
use std::convert::Infallible;
use std::fmt;

use crate::syntax::{
    AMBIENT, BoundDecl, BoundExpr, CapParam, Count, DynHolds, FloatTy, FnTy, HOME, IntTy, Kind,
    Lane, Len, Mutability, OriginPath, RegionClass, Span, Ty, TypeParam,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TyVar(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegVar(pub u32);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IRegion {
    Named(String),
    Var(RegVar),
}

impl fmt::Display for IRegion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IRegion::Named(s) => f.write_str(s),
            IRegion::Var(RegVar(i)) => write!(f, "_r{i}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ICapParam {
    pub name: String,
    pub effect: String,
    pub region: Option<IRegion>,
    pub bound: BoundDecl,
    pub span: Span,
    pub effect_args: Vec<(ITy, Span)>,
}

impl ICapParam {
    pub fn from_cap_param(c: &CapParam) -> Self {
        ICapParam {
            name: c.name.clone(),
            effect: c.effect.clone(),
            region: c.region.as_ref().map(|r| IRegion::Named(r.clone())),
            bound: c.bound.clone(),
            span: c.span,
            effect_args: c
                .effect_args
                .iter()
                .map(|(t, sp)| (ITy::from_ty(t), *sp))
                .collect(),
        }
    }

    /// `self` with its region and effect arguments' regions mapped by `f`.
    fn map_regions(&self, f: &dyn Fn(&IRegion) -> IRegion) -> ICapParam {
        ICapParam {
            region: self.region.as_ref().map(f),
            effect_args: (self.effect_args.iter())
                .map(|(a, sp)| (a.map_regions(f), *sp))
                .collect(),
            ..self.clone()
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ITy {
    Var(TyVar),
    Unit,
    Int,
    Bool,
    Char,
    Str,
    Never,
    Error,
    Named(String, Option<IRegion>, Vec<ITy>),
    Boxed(IRegion, Box<ITy>),
    Borrow(Mutability, Box<ITy>, Option<Vec<OriginPath>>),
    RRef(IRegion, Box<ITy>),
    Ptr(IRegion, Box<ITy>),
    Mem(IRegion),
    /// `[T]`, unsized and region-free: where it lives is its borrow's origins.
    Slice(Box<ITy>),
    Gen(IRegion, Box<ITy>),
    Rc(Count, IRegion, Box<ITy>),
    Cont(Box<ITy>, Kind),
    Queue(Box<ITy>, Kind),
    NewQueue,
    Waker,
    Fd,
    /// `Group`: a task group of an executor's table (core.md R-Held clause 11).
    Group,
    Atomic(Box<ITy>),
    Mutex(Box<ITy>),
    Slots(Box<ITy>, Kind),
    NewSlots,
    Owner(RegionClass, Vec<ITy>),
    Fn(
        Vec<String>,
        Vec<ICapParam>,
        Vec<ITy>,
        Box<ITy>,
        Option<BoundExpr>,
        bool,
    ),
    /// `Box[r] dyn [mut] [&] fn[c̄](τ̄) -> τ`: the function type is an `ITy::Fn` with no region
    /// parameters, no limit and not `portable`.
    Dyn(IRegion, Mutability, DynHolds, Box<ITy>),
    Param(String),
    Fixed(IntTy),
    Float(FloatTy),
    /// `Simd[n] T`, `Mask[n] T`: their lanes are written, so they hold no variable.
    Simd(Len, Lane),
    Mask(Len, Lane),
    /// `[T; N]`: Core W `Array[n] T` (R-Array). A `const` length goes by its Core W name, its
    /// value the checker's to compare.
    Array(Len, Box<ITy>),
}

/// The variants with no type inside: what every structural walk passes through unchanged.
macro_rules! leaf_ity {
    () => {
        ITy::Var(_)
            | ITy::Unit
            | ITy::Int
            | ITy::Bool
            | ITy::Char
            | ITy::Str
            | ITy::Never
            | ITy::Error
            | ITy::NewQueue
            | ITy::Waker
            | ITy::Fd
            | ITy::Group
            | ITy::NewSlots
            | ITy::Param(_)
            | ITy::Fixed(_)
            | ITy::Float(_)
            | ITy::Simd(..)
            | ITy::Mask(..)
    };
}

impl ITy {
    /// The prelude's `Option<t>`.
    pub fn option(t: ITy) -> ITy {
        ITy::Named("Option".into(), None, vec![t])
    }

    /// Whether a type parameter may stand for it (`Ty::is_sized`).
    pub fn is_sized(&self) -> bool {
        !matches!(self, ITy::Slice(_))
    }

    /// The prelude's `Result<t, e>`.
    pub fn result(t: ITy, e: ITy) -> ITy {
        ITy::Named("Result".into(), None, vec![t, e])
    }

    /// `[u8]`, the unsized byte view.
    pub fn u8_slice() -> ITy {
        ITy::Slice(Box::new(ITy::Fixed(IntTy::U8)))
    }

    /// `&[u8]` or `&mut [u8]`, with no declared origins.
    pub fn byte_view(m: Mutability) -> ITy {
        ITy::Borrow(m, Box::new(ITy::u8_slice()), None)
    }

    /// Whether this is `u8`.
    pub fn is_u8(&self) -> bool {
        matches!(self, ITy::Fixed(IntTy::U8))
    }

    /// Whether this is a borrow of `[u8]` of mutability `m`, whatever its origins.
    pub fn is_byte_view(&self, m: Mutability) -> bool {
        matches!(self, ITy::Borrow(bm, t, _) if *bm == m && matches!(&**t, ITy::Slice(e) if e.is_u8()))
    }

    pub fn from_ty(ty: &Ty) -> Self {
        match ty {
            Ty::Unit => ITy::Unit,
            Ty::Int => ITy::Int,
            Ty::Bool => ITy::Bool,
            Ty::Char => ITy::Char,
            Ty::Str => ITy::Str,
            Ty::Never => ITy::Never,
            Ty::Error => ITy::Error,
            Ty::Named(n, h, args) => ITy::Named(
                n.to_string(),
                h.as_ref().map(|r| IRegion::Named(r.to_string())),
                args.iter().map(ITy::from_ty).collect(),
            ),
            Ty::Boxed(r, t) => ITy::Boxed(IRegion::Named(r.clone()), Box::new(ITy::from_ty(t))),
            Ty::Borrow(m, t, origs) => ITy::Borrow(*m, Box::new(ITy::from_ty(t)), origs.clone()),
            Ty::RRef(r, t) => ITy::RRef(IRegion::Named(r.clone()), Box::new(ITy::from_ty(t))),
            Ty::Ptr(r, t) => ITy::Ptr(IRegion::Named(r.clone()), Box::new(ITy::from_ty(t))),
            Ty::Mem(r) => ITy::Mem(IRegion::Named(r.clone())),
            Ty::Slice(t) => ITy::Slice(Box::new(ITy::from_ty(t))),
            Ty::Gen(r, t) => ITy::Gen(IRegion::Named(r.clone()), Box::new(ITy::from_ty(t))),
            Ty::Rc(c, r, t) => ITy::Rc(*c, IRegion::Named(r.clone()), Box::new(ITy::from_ty(t))),
            Ty::Cont(t, k) => ITy::Cont(Box::new(ITy::from_ty(t)), *k),
            Ty::Queue(t, k) => ITy::Queue(Box::new(ITy::from_ty(t)), *k),
            Ty::NewQueue => ITy::NewQueue,
            Ty::Waker => ITy::Waker,
            Ty::Fd => ITy::Fd,
            Ty::Group => ITy::Group,
            Ty::Atomic(t) => ITy::Atomic(Box::new(ITy::from_ty(t))),
            Ty::Mutex(t) => ITy::Mutex(Box::new(ITy::from_ty(t))),
            Ty::Slots(t, k) => ITy::Slots(Box::new(ITy::from_ty(t)), *k),
            Ty::NewSlots => ITy::NewSlots,
            Ty::Answer(_) => ITy::Error,
            Ty::Owner(c, _, ts) => ITy::Owner(*c, ts.iter().map(ITy::from_ty).collect()),
            Ty::Dyn(r, m, h, f) => ITy::Dyn(
                IRegion::Named(r.clone()),
                *m,
                *h,
                Box::new(ITy::from_ty(&Ty::Fn(f.clone()))),
            ),
            Ty::Fn(f) => ITy::Fn(
                f.rparams.clone(),
                f.caps.iter().map(ICapParam::from_cap_param).collect(),
                f.params.iter().map(ITy::from_ty).collect(),
                Box::new(ITy::from_ty(&f.ret)),
                f.limit.clone(),
                f.portable,
            ),
            Ty::Param(n) => ITy::Param(n.clone()),
            Ty::Fixed(it) => ITy::Fixed(*it),
            Ty::Float(ft) => ITy::Float(*ft),
            Ty::Simd(n, l) => ITy::Simd(n.clone(), *l),
            Ty::Array(n, t) => ITy::Array(n.clone(), Box::new(ITy::from_ty(t))),
            Ty::Mask(n, l) => ITy::Mask(n.clone(), *l),
        }
    }

    /// `self` as a Core W type, each node first followed through `resolve`, each type variable
    /// what `var` makes of it, each region what `reg` names.
    pub fn to_ty<'a, E>(
        &'a self,
        resolve: &dyn Fn(&'a ITy) -> &'a ITy,
        var: &dyn Fn(TyVar) -> Result<Ty, E>,
        reg: &dyn Fn(&IRegion) -> String,
    ) -> Result<Ty, E> {
        let z = |t: &'a ITy| t.to_ty(resolve, var, reg);
        let boxed = |t: &'a ITy| z(t).map(Box::new);
        let all = |ts: &'a [ITy]| ts.iter().map(z).collect::<Result<Vec<_>, E>>();
        Ok(match resolve(self) {
            ITy::Var(v) => return var(*v),
            ITy::Unit => Ty::Unit,
            ITy::Int => Ty::Int,
            ITy::Bool => Ty::Bool,
            ITy::Char => Ty::Char,
            ITy::Str => Ty::Str,
            ITy::Never => Ty::Never,
            ITy::Error => Ty::Error,
            ITy::Waker => Ty::Waker,
            ITy::Fd => Ty::Fd,
            ITy::Group => Ty::Group,
            ITy::NewQueue => Ty::NewQueue,
            ITy::NewSlots => Ty::NewSlots,
            ITy::Param(n) => Ty::Param(n.clone()),
            ITy::Fixed(it) => Ty::Fixed(*it),
            ITy::Float(ft) => Ty::Float(*ft),
            ITy::Simd(n, l) => Ty::Simd(n.clone(), *l),
            ITy::Mask(n, l) => Ty::Mask(n.clone(), *l),
            ITy::Named(n, h, args) => Ty::Named(
                n.as_str().into(),
                h.as_ref().map(|r| reg(r).into()),
                all(args)?,
            ),
            ITy::Boxed(r, inner) => Ty::Boxed(reg(r), boxed(inner)?),
            ITy::RRef(r, inner) => Ty::RRef(reg(r), boxed(inner)?),
            ITy::Ptr(r, inner) => Ty::Ptr(reg(r), boxed(inner)?),
            ITy::Mem(r) => Ty::Mem(reg(r)),
            ITy::Slice(inner) => Ty::Slice(boxed(inner)?),
            ITy::Gen(r, inner) => Ty::Gen(reg(r), boxed(inner)?),
            ITy::Borrow(m, inner, origs) => Ty::Borrow(*m, boxed(inner)?, origs.clone()),
            ITy::Rc(c, r, inner) => Ty::Rc(*c, reg(r), boxed(inner)?),
            ITy::Atomic(inner) => Ty::Atomic(boxed(inner)?),
            ITy::Mutex(inner) => Ty::Mutex(boxed(inner)?),
            ITy::Array(n, inner) => Ty::Array(n.clone(), boxed(inner)?),
            ITy::Cont(inner, k) => Ty::Cont(boxed(inner)?, *k),
            ITy::Queue(inner, k) => Ty::Queue(boxed(inner)?, *k),
            ITy::Slots(inner, k) => Ty::Slots(boxed(inner)?, *k),
            ITy::Owner(c, ts) => Ty::Owner(*c, None, all(ts)?),
            ITy::Fn(rps, caps, ps, ret, env, port) => Ty::Fn(Box::new(FnTy {
                rparams: rps.clone(),
                caps: (caps.iter())
                    .map(|c| {
                        Ok(CapParam {
                            name: c.name.clone(),
                            effect: c.effect.clone(),
                            region: c.region.as_ref().map(reg),
                            bound: c.bound.clone(),
                            span: c.span,
                            binder: None,
                            effect_args: (c.effect_args.iter())
                                .map(|(a, s)| Ok((z(a)?, *s)))
                                .collect::<Result<_, E>>()?,
                            reserve: false,
                        })
                    })
                    .collect::<Result<_, E>>()?,
                params: all(ps)?,
                ret: z(ret)?,
                limit: env.clone(),
                portable: *port,
            })),
            ITy::Dyn(r, m, h, f) => match z(f)? {
                Ty::Fn(ft) => Ty::Dyn(reg(r), *m, *h, ft),
                _ => Ty::Error,
            },
        })
    }

    /// `self` (resolved) as a message shows it to the user: its regions and a borrow's origin
    /// erased, and a part not inferred yet `_`, as the user writes it, never its variable (`_2`).
    pub fn user_shown(&self) -> String {
        fn plain(t: &ITy) -> ITy {
            match t {
                ITy::Var(_) => ITy::Param("_".to_string()),
                ITy::Borrow(m, inner, _) => ITy::Borrow(*m, Box::new(plain(inner)), None),
                t => t.map_children(plain, Clone::clone),
            }
        }
        plain(&self.erase_regions()).to_string()
    }

    /// Whether `self` names a type parameter that `is` holds of, at any depth.
    pub fn names_param(&self, is: &impl Fn(&str) -> bool) -> bool {
        matches!(self, ITy::Param(p) if is(p)) || self.any_child(|c| c.names_param(is))
    }

    /// Whether `f` holds of a type directly inside `self`: an argument, a pointee, a payload,
    /// a capability's effect argument, a parameter or a result.
    pub fn any_child(&self, mut f: impl FnMut(&ITy) -> bool) -> bool {
        match self {
            ITy::Named(_, _, args) | ITy::Owner(_, args) => args.iter().any(f),
            ITy::Boxed(_, inner)
            | ITy::RRef(_, inner)
            | ITy::Ptr(_, inner)
            | ITy::Slice(inner)
            | ITy::Gen(_, inner)
            | ITy::Borrow(_, inner, _)
            | ITy::Rc(_, _, inner)
            | ITy::Atomic(inner)
            | ITy::Mutex(inner)
            | ITy::Array(_, inner)
            | ITy::Cont(inner, _)
            | ITy::Queue(inner, _)
            | ITy::Slots(inner, _)
            | ITy::Dyn(_, _, _, inner) => f(inner),
            ITy::Fn(_, caps, ps, ret, _, _) => (caps.iter().flat_map(|c| &c.effect_args))
                .map(|(a, _)| a)
                .chain(ps)
                .chain([&**ret])
                .any(f),
            leaf_ity!() | ITy::Mem(_) => false,
        }
    }

    /// `self` with each type directly inside it (as `any_child` visits them) mapped by `ty`, and
    /// each region at this level (a pointer's, a home, a capability's) by `reg`;
    /// a function type's region parameters are not bound here: `map_regions` excludes them.
    pub fn map_children(
        &self,
        mut ty: impl FnMut(&ITy) -> ITy,
        reg: impl Fn(&IRegion) -> IRegion,
    ) -> ITy {
        let mut boxed = |t: &ITy| Box::new(ty(t));
        match self {
            ITy::Named(n, h, args) => ITy::Named(
                n.clone(),
                h.as_ref().map(&reg),
                args.iter().map(ty).collect(),
            ),
            ITy::Boxed(r, t) => ITy::Boxed(reg(r), boxed(t)),
            ITy::RRef(r, t) => ITy::RRef(reg(r), boxed(t)),
            ITy::Ptr(r, t) => ITy::Ptr(reg(r), boxed(t)),
            ITy::Mem(r) => ITy::Mem(reg(r)),
            ITy::Slice(t) => ITy::Slice(boxed(t)),
            ITy::Gen(r, t) => ITy::Gen(reg(r), boxed(t)),
            ITy::Borrow(m, t, origs) => ITy::Borrow(*m, boxed(t), origs.clone()),
            ITy::Rc(c, r, t) => ITy::Rc(*c, reg(r), boxed(t)),
            ITy::Atomic(t) => ITy::Atomic(boxed(t)),
            ITy::Mutex(t) => ITy::Mutex(boxed(t)),
            ITy::Array(n, t) => ITy::Array(n.clone(), boxed(t)),
            ITy::Cont(t, k) => ITy::Cont(boxed(t), *k),
            ITy::Queue(t, k) => ITy::Queue(boxed(t), *k),
            ITy::Slots(t, k) => ITy::Slots(boxed(t), *k),
            ITy::Dyn(r, m, h, f) => ITy::Dyn(reg(r), *m, *h, boxed(f)),
            ITy::Fn(rps, caps, ps, r, e, port) => {
                let caps = (caps.iter())
                    .map(|c| ICapParam {
                        region: c.region.as_ref().map(&reg),
                        effect_args: (c.effect_args.iter()).map(|(a, sp)| (ty(a), *sp)).collect(),
                        ..c.clone()
                    })
                    .collect();
                let ps = ps.iter().map(&mut ty).collect();
                ITy::Fn(rps.clone(), caps, ps, Box::new(ty(r)), e.clone(), *port)
            }
            ITy::Owner(c, ts) => ITy::Owner(*c, ts.iter().map(ty).collect()),
            t @ leaf_ity!() => t.clone(),
        }
    }

    pub fn map_regions(&self, f: &dyn Fn(&IRegion) -> IRegion) -> ITy {
        match self {
            // The function type's own region parameters are bound in it.
            ITy::Fn(rps, ..) => {
                let f_inner = |reg: &IRegion| match reg {
                    IRegion::Named(n) if rps.iter().any(|rp| rp == n) => reg.clone(),
                    _ => f(reg),
                };
                self.map_children(|t| t.map_regions(&f_inner), f_inner)
            }
            // What an owner lists lives in its own region, `home`.
            ITy::Owner(..) => {
                let f_home = |r: &IRegion| match r {
                    IRegion::Named(n) if n == HOME => r.clone(),
                    _ => f(r),
                };
                self.map_children(|t| t.map_regions(&f_home), f_home)
            }
            _ => self.map_children(|t| t.map_regions(f), f),
        }
    }

    pub fn subst_region(&self, from: &str, to: &IRegion) -> ITy {
        self.map_regions(&|r| match r {
            IRegion::Named(n) if n == from => to.clone(),
            _ => r.clone(),
        })
    }

    pub fn erase_regions(&self) -> ITy {
        self.map_regions(&|_| IRegion::Named(AMBIENT.to_string()))
    }

    pub fn same_up_to_regions(a: &[ITy], b: &[ITy]) -> bool {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(x, y)| x.erase_regions() == y.erase_regions())
    }

    pub fn rebind_to(&self, to: &ITy) -> std::borrow::Cow<'_, ITy> {
        use std::borrow::Cow;
        match (self, to) {
            (ITy::Fn(rb, cb, ps, r, e, port), ITy::Fn(ra, ..))
                if ra != rb && ra.len() == rb.len() =>
            {
                let rsub = |reg: &IRegion| match reg {
                    IRegion::Named(n) => rb
                        .iter()
                        .position(|x| x == n)
                        .map_or_else(|| reg.clone(), |i| IRegion::Named(ra[i].clone())),
                    IRegion::Var(_) => reg.clone(),
                };
                let caps = cb.iter().map(|c| c.map_regions(&rsub)).collect();
                let ps = ps.iter().map(|p| p.map_regions(&rsub)).collect();
                Cow::Owned(ITy::Fn(
                    ra.clone(),
                    caps,
                    ps,
                    Box::new(r.map_regions(&rsub)),
                    e.clone(),
                    *port,
                ))
            }
            _ => Cow::Borrowed(self),
        }
    }

    pub fn subst_ty<S: Subst + ?Sized>(&self, subst: &S) -> ITy {
        if subst.is_empty() {
            return self.clone();
        }
        match self {
            ITy::Param(n) => subst.find(n).map_or_else(|| self.clone(), ITy::clone),
            ITy::Named(n, None, args)
                if args.is_empty()
                    && let Some(v) = subst.find(n) =>
            {
                v.clone()
            }
            _ => self.map_children(|t| t.subst_ty(subst), IRegion::clone),
        }
    }
}

/// A substitution of types for type parameters by name: what it maps a name to is the type of
/// the first pair naming it.
pub trait Subst {
    fn find(&self, name: &str) -> Option<&ITy>;
    fn is_empty(&self) -> bool;
}

/// The type of the first pair naming `name`.
fn find_pair<'a>(pairs: &'a [(String, ITy)], name: &str) -> Option<&'a ITy> {
    pairs.iter().find(|(k, _)| k == name).map(|(_, v)| v)
}

impl Subst for Vec<(String, ITy)> {
    fn find(&self, name: &str) -> Option<&ITy> {
        find_pair(self, name)
    }

    fn is_empty(&self) -> bool {
        Vec::is_empty(self)
    }
}

/// A substitution applied to many types (an instance's signature or members), indexed by name
/// once it has more than a few pairs: `find` is a lookup, not a scan.
#[derive(Clone, Debug, Default)]
pub struct ISubst {
    pairs: Vec<(String, ITy)>,
    /// Each name's first pair, once there are more than `ISubst::SCAN`.
    first: Option<HashMap<String, usize>>,
}

impl ISubst {
    /// Up to this many pairs are scanned.
    const SCAN: usize = 8;

    pub fn new(pairs: Vec<(String, ITy)>) -> Self {
        let first = (pairs.len() > Self::SCAN).then(|| {
            let mut first = HashMap::with_capacity(pairs.len());
            for (i, (k, _)) in pairs.iter().enumerate() {
                first.entry(k.clone()).or_insert(i);
            }
            first
        });
        ISubst { pairs, first }
    }
}

impl Subst for ISubst {
    fn find(&self, name: &str) -> Option<&ITy> {
        match &self.first {
            Some(first) => first.get(name).map(|&i| &self.pairs[i].1),
            None => find_pair(&self.pairs, name),
        }
    }

    fn is_empty(&self) -> bool {
        self.pairs.is_empty()
    }
}

pub fn subst_ty_to_ity<S: Subst + ?Sized>(ty: &Ty, subst: &S) -> ITy {
    ITy::from_ty(ty).subst_ty(subst)
}

/// Member type `ty` (a field's, a payload's) of a struct or enum instance whose type arguments
/// are `sub` and whose home, if it is homed, is `home`.
pub fn member_ty<S: Subst + ?Sized>(ty: &Ty, sub: &S, home: Option<&IRegion>) -> ITy {
    let t = subst_ty_to_ity(ty, sub);
    match home {
        Some(h) => t.subst_region(HOME, h),
        None => t,
    }
}

pub fn fill_ity_defaults(tparams: &[TypeParam], args: &mut Vec<ITy>) {
    let tps: Vec<&TypeParam> = TypeParam::types(tparams).collect();
    for tp in tps.iter().skip(args.len()) {
        let Some((dflt, _)) = &tp.default else { break };
        let sub: Vec<(String, ITy)> = (tps.iter().map(|tp| tp.name.clone()))
            .zip(args.iter().cloned())
            .collect();
        args.push(subst_ty_to_ity(dflt, &sub));
    }
}

/// An effect instance as a message names it: `Cell<Int>`, or `Alloc` with no arguments; a type
/// inference has not fixed is `_`, never its internal variable.
pub fn fmt_ieffect(name: &str, args: &[ITy]) -> String {
    if args.is_empty() {
        return name.to_string();
    }
    let ts: Vec<String> = args.iter().map(fmt_ity).collect();
    format!("{name}<{}>", ts.join(", "))
}

/// A type as a message names it, a type inference has not fixed as `_` (`fmt_ieffect`).
pub fn fmt_ity(a: &ITy) -> String {
    let t = a.to_ty(
        &|t| t,
        &|_| Ok::<_, Infallible>(Ty::Param("_".to_string())),
        &IRegion::to_string,
    );
    match t {
        Ok(t) => t.to_string(),
        Err(e) => match e {},
    }
}

/// As the Core W type it stands for, with a variable shown `_i` and a region variable `_ri`.
impl fmt::Display for ITy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let shown = self.to_ty(
            &|t| t,
            &|TyVar(i)| Ok::<_, Infallible>(Ty::Param(format!("_{i}"))),
            &IRegion::to_string,
        );
        match shown {
            Ok(t) => write!(f, "{t}"),
            Err(e) => match e {},
        }
    }
}
