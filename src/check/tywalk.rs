//! Pure helpers over types and declarations that every layer of the checker may use: they read
//! syntax only, never an `Index` or a unit's state.

use super::*;

/// `foreign` as the ambient atom sets of the call graph (`Reach::ambient`) and interface lines
/// spell it (`syntax::DIVERGE` is `diverge`'s).
pub(super) const FOREIGN: &str = GroundAtom::Foreign.name();

pub(super) fn kind_conforms(declared: Kind, clause: Kind) -> bool {
    use Kind::*;
    clause == declared
        || matches!(
            (declared, clause),
            (Raise, Terminal) | (Fallible, Tail) | (Once, Linear) | (Once, Tail) | (Linear, Tail)
        )
}

/// Whether an argument of type `got` unsizes to the parameter type `want` (R-Bytes): `&Bytes[n]`
/// to `&Bytes`, `&mut Bytes[n]` to `&mut Bytes` or `&Bytes`, and an unsized `&mut Bytes` to
/// `&Bytes` (a shared reborrow, so a read-only callee sees the same bytes). It applies only at
/// call-argument positions, so a `let` or a return never sees an unsized `Bytes` built from a
/// sized one.
pub(super) fn unsizes_bytes(want: &Ty, got: &Ty) -> bool {
    match (want, got) {
        (Ty::Borrow(wm, wi, _), Ty::Borrow(gm, gi, _)) => {
            let mut_ok = gm.is_mut() || !wm.is_mut();
            matches!(**wi, Ty::Bytes(None)) && matches!(**gi, Ty::Bytes(_)) && mut_ok
        }
        _ => false,
    }
}
/// The type parameters a value of `t` holds by value (not behind a pointer or borrow).
pub(super) fn by_value_params(t: &Ty, out: &mut Vec<String>) {
    match t {
        Ty::Param(p) => out.push(p.clone()),
        Ty::Named(_, _, args) => args.iter().for_each(|a| by_value_params(a, out)),
        Ty::Boxed(_, i) | Ty::Rc(_, _, i) | Ty::Mutex(i) | Ty::Array(_, i) => {
            by_value_params(i, out)
        }
        Ty::Owner(_, _, ts) => ts.iter().for_each(|x| by_value_params(x, out)),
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
        | Ty::Fn(_)
        | Ty::Dyn(..) => {}
    }
}

/// Whether `t` names its value's home region (`home`): a home-relative type.
pub(super) fn mentions_home(t: &Ty) -> bool {
    let mut rs = Vec::new();
    t.regions(&mut rs);
    rs.iter().any(|r| r == HOME)
}

/// `t` through borrows: the storage a referent node or a local holds.
pub(super) fn strip_borrows(mut t: &Ty) -> &Ty {
    while let Ty::Borrow(_, inner, _) = t {
        t = inner;
    }
    t
}

/// `t` through every borrow, box and reference: what a field step reads from.
pub(super) fn strip_pointers(mut t: &Ty) -> &Ty {
    while let Ty::Borrow(_, inner, _)
    | Ty::Boxed(_, inner)
    | Ty::RRef(_, inner)
    | Ty::Rc(_, _, inner) = t
    {
        t = inner;
    }
    t
}

/// Whether declared type `t` names a type parameter among `destroys`: a value of it may hold
/// one, which the code whose summary that is may destroy (decision 715).
pub(super) fn names_destroyed(t: &Ty, destroys: &BTreeSet<String>) -> bool {
    let mut names = Vec::new();
    ty_params(t, &mut names);
    names.iter().any(|n| destroys.contains(n))
}

/// The type parameters `t` names, at any depth.
pub(super) fn ty_params(t: &Ty, out: &mut Vec<String>) {
    any_ty_param(t, &mut |n| {
        out.push(n.to_owned());
        false
    });
}

/// Whether `t` names a type parameter among `names`, at any depth, without collecting them.
pub(super) fn names_ty_param(t: &Ty, names: &[String]) -> bool {
    any_ty_param(t, &mut |n| names.iter().any(|m| m == n))
}

/// Whether `hit` holds of a type parameter `t` names, at any depth: the one walk `ty_params`
/// and `names_ty_param` share, stopping at the first hit.
fn any_ty_param(t: &Ty, hit: &mut impl FnMut(&str) -> bool) -> bool {
    match t {
        Ty::Param(p) => hit(p),
        Ty::Named(_, _, args) => args.iter().any(|a| any_ty_param(a, hit)),
        Ty::Boxed(_, i)
        | Ty::Borrow(_, i, _)
        | Ty::RRef(_, i)
        | Ty::Ptr(_, i)
        | Ty::Slice(_, i)
        | Ty::Gen(_, i)
        | Ty::Rc(_, _, i)
        | Ty::Atomic(i)
        | Ty::Mutex(i)
        | Ty::Cont(i, _)
        | Ty::Queue(i, _)
        | Ty::Slots(i, _)
        | Ty::Array(_, i) => any_ty_param(i, hit),
        Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
            f.params.iter().any(|p| any_ty_param(p, hit)) || any_ty_param(&f.ret, hit)
        }
        Ty::Owner(_, _, ts) => ts.iter().any(|x| any_ty_param(x, hit)),
        scalar_ty!() | Ty::Mem(_) => false,
    }
}

/// Whether a parameter type is or borrows a region owner, so the parameter's name is a region
/// of the signature (W-Name).
pub(super) fn binds_region(ty: &Ty) -> bool {
    match ty {
        Ty::Owner(..) => true,
        Ty::Borrow(_, t, _) => matches!(**t, Ty::Owner(..)),
        _ => false,
    }
}

/// `usize`.
pub(super) const USIZE: Ty = Ty::Fixed(IntTy::Usize);

/// What a call handed an argument writes through it when that is only the place it lends,
/// whose writes the callee's footprint covers (`lent`).
pub(super) enum Lent<'e> {
    /// `&mut place`.
    Place(&'e Expr),
    /// An `&mut` local, lending its pointee.
    Pointee(&'e Expr),
}

impl Lent<'_> {
    /// The lent place: `place`, or `*x` for an `&mut` local `x`.
    pub(super) fn place(&self) -> Cow<'_, Expr> {
        match *self {
            Lent::Place(p) => Cow::Borrowed(p),
            Lent::Pointee(x) => Cow::Owned(Expr {
                kind: ExprKind::Deref(Box::new(x.clone()), Vec::new()),
                span: x.span,
                id: x.id,
            }),
        }
    }
}

/// The place a call handed `arg` of type `ty` lends, when it writes through `arg` only there.
pub(super) fn lent<'e>(arg: &'e Expr, ty: &Ty) -> Option<Lent<'e>> {
    match &arg.kind {
        ExprKind::Borrow(Mutability::Mut, place) => Some(Lent::Place(place)),
        ExprKind::Var(_) if matches!(ty, Ty::Borrow(Mutability::Mut, ..)) => {
            Some(Lent::Pointee(arg))
        }
        _ => None,
    }
}
