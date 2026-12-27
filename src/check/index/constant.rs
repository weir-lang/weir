//! What a constant written in place is (W-Const clause 7): its value, computed from the literals,
//! `const`s and constructors it is made of, for the static a borrow of it names.

use super::*;
use crate::syntax::{ConstValue, FloatOp, Frozen as Value, ProvedOp};

/// Whether `ty` is frozen (W-Const clause 1): `Unit`, `Bool`, `char`, `Int`, a fixed-width integer,
/// `Str`, a shared `&Slice u8` view of static bytes, an array of a frozen type, or a `forget`
/// struct or enum without a home whose fields are frozen; else the first part that is not.
pub(in crate::check) fn not_frozen(idx: &Index, ty: &Ty, seen: &mut Vec<Ty>) -> Option<Ty> {
    match ty {
        Ty::Unit
        | Ty::Bool
        | Ty::Char
        | Ty::Int
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Str
        | Ty::Error => None,
        // A static byte view, as a byte string is: it borrows nothing, as a `Str` owns nothing.
        Ty::Borrow(Mutability::Shared, _, None) if ty.is_byte_view(Mutability::Shared) => None,
        Ty::Array(_, t) => not_frozen(idx, t, seen),
        // A vector has no frozen form: a `const` of one is written as its lanes' `const`s.
        Ty::Simd(..) | Ty::Mask(..) => Some(ty.clone()),
        Ty::Named(n, None, targs) if !idx.homed(n) => {
            let key = idx.once(ty);
            if seen.contains(&key) {
                return None;
            }
            if idx.destr_with(ty, TParams::NONE) != Destr::Forget
                || idx.needs_drop_with(ty, TParams::NONE)
            {
                return Some(ty.clone());
            }
            seen.push(key);
            let fields = idx.fields_at(n, targs)?;
            fields.iter().find_map(|f| not_frozen(idx, f, seen))
        }
        Ty::Named(..)
        | Ty::Never
        | Ty::NewQueue
        | Ty::Waker
        | Ty::Fd
        | Ty::Group
        | Ty::Mem(_)
        | Ty::NewSlots
        | Ty::Answer(_)
        | Ty::Dyn(..)
        | Ty::Param(_)
        | Ty::Owner(..)
        | Ty::Fn(..)
        | Ty::Borrow(..)
        | Ty::Boxed(..)
        | Ty::RRef(..)
        | Ty::Ptr(..)
        | Ty::Slice(..)
        | Ty::Gen(..)
        | Ty::Rc(..)
        | Ty::Cont(..)
        | Ty::Queue(..)
        | Ty::Atomic(_)
        | Ty::Mutex(_)
        | Ty::Slots(..) => Some(ty.clone()),
    }
}

impl<'p> Index<'p> {
    /// Whether `e` is written as a constant that has a static (`Expr::is_static`), so that `&e`
    /// is the static's borrow in a program the checker accepted.
    pub fn is_static(&self, e: &Expr) -> bool {
        e.is_static(&|n| self.variant(n).is_some())
    }

    /// Whether `ty` is frozen (W-Const clause 1).
    pub fn is_frozen(&self, ty: &Ty) -> bool {
        not_frozen(self, ty, &mut Vec::new()).is_none()
    }

    /// The value of constant `e`, its literals of the types the check gave them; `None` for any
    /// other expression, a negative constant past its type, and a `const` without a value.
    pub fn constant(&self, e: &Expr) -> Option<ConstValue> {
        let int = |t: Option<IntTy>, n: i128| match t {
            Some(it) => (Ty::Fixed(it), Value::Int(it.wrap(n))),
            None => (Ty::Int, Value::Int(n)),
        };
        let (ty, value) = match &e.kind {
            ExprKind::Unit => (Ty::Unit, Value::Unit),
            ExprKind::Int(n) => int(self.literal(e), i128::from(*n)),
            ExprKind::IntLit(n, t) => int(t.or_else(|| self.literal(e)), i128::from(*n)),
            ExprKind::FloatLit(s, t) => {
                let ft = t.unwrap_or_else(|| self.float_literal(e));
                (Ty::Float(ft), Value::Float(ft.lit_bits(s)?))
            }
            ExprKind::Bool(b) => (Ty::Bool, Value::Bool(*b)),
            ExprKind::Char(c) => (Ty::Char, Value::Char(*c)),
            ExprKind::Str(s) => (Ty::Str, Value::Str(s.clone())),
            ExprKind::ByteStr(b) => (Ty::byte_view(Mutability::Shared), Value::View(b.clone())),
            ExprKind::Const(_, v) => return v.as_deref().cloned(),
            ExprKind::Field(b, f) => {
                let b = self.constant(b)?;
                let (Ty::Named(n, _, targs), Value::Struct(vs)) = (&b.ty, b.value) else {
                    return None;
                };
                let k = (self.struct_decl(n)?.fields.iter()).position(|d| d.name == *f)?;
                let ty = self.fields_at(n, targs)?.get(k)?.clone();
                (ty, vs.into_iter().nth(k)?)
            }
            ExprKind::ArrayLit(es) => {
                let vs = (es.iter().map(|x| self.constant(x))).collect::<Option<Vec<_>>>()?;
                self.array_value(e, vs)?
            }
            ExprKind::StructLit(n, targs, fields) => {
                let decl = self.struct_decl(n)?;
                let vs = (decl.fields.iter())
                    .map(|d| {
                        let f = fields.iter().find(|f| f.name == d.name)?;
                        Some(self.constant(&f.value)?.value)
                    })
                    .collect::<Option<Vec<_>>>()?;
                (named(n, targs), Value::Struct(vs))
            }
            ExprKind::Var(n) => {
                let (en, v) = self.variant(n)?;
                (named(&en.name, &[]), Value::Variant(v.name.clone(), vec![]))
            }
            ExprKind::Call {
                callee,
                targs,
                args,
                ..
            } => match (Builtin::from_name(callee), &args[..]) {
                (Some(Builtin::Array(ArrayOp::Repeat)), [x, n]) => {
                    let n = usize::try_from(n.kind.as_len()?.value()?).ok()?;
                    let x = self.constant(x)?;
                    let elem = x.ty.clone();
                    let (ty, v) = self.array_value(e, vec![x; n.max(1)])?;
                    match n {
                        0 => empty(elem),
                        _ => (ty, v),
                    }
                }
                (Some(Builtin::Array(ArrayOp::Empty)), []) => empty(targs.first()?.0.clone()),
                (Some(Builtin::Proved(ProvedOp::Sub)), [a, b]) => {
                    let (a, b) = (self.constant(a)?, self.constant(b)?);
                    let n = a.as_int()?.checked_sub(b.as_int()?)?;
                    let fits = match &b.ty {
                        Ty::Fixed(it) => it.wrap(n) == n,
                        _ => i64::try_from(n).is_ok(),
                    };
                    (b.ty, Value::Int(fits.then_some(n)?))
                }
                (Some(Builtin::Float(FloatOp::Neg)), [x]) => {
                    let ConstValue {
                        ty: Ty::Float(ft),
                        value: Value::Float(bits),
                    } = self.constant(x)?
                    else {
                        return None;
                    };
                    match crate::float::apply(FloatOp::Neg, ft, &[bits]) {
                        crate::float::Out::Float(bits) => (Ty::Float(ft), Value::Float(bits)),
                        _ => return None,
                    }
                }
                _ => {
                    let (en, v) = self.variant(callee)?;
                    let vs = (args.iter().map(|x| Some(self.constant(x)?.value)))
                        .collect::<Option<Vec<_>>>()?;
                    (named(&en.name, targs), Value::Variant(v.name.clone(), vs))
                }
            },
            _ => return None,
        };
        Some(ConstValue { ty, value })
    }

    /// The array literal or `array_repeat` call `e` of elements `vs`, at least one: of the element
    /// type the check gave it, else the first's.
    fn array_value(&self, e: &Expr, vs: Vec<ConstValue>) -> Option<(Ty, Value)> {
        let elem = (self.array_elem(e))
            .map_or_else(|| Some(vs.first()?.ty.clone()), |t| Some(t.clone()))?;
        let len = Len::Lit(vs.len() as u64);
        let value = match elem {
            Ty::Fixed(IntTy::U8) => {
                let byte = |v: &ConstValue| u8::try_from(v.as_int()?).ok();
                Value::Bytes(vs.iter().map(byte).collect::<Option<_>>()?)
            }
            _ => Value::Array(vs.into_iter().map(|v| v.value).collect()),
        };
        Some((Ty::Array(len, Box::new(elem)), value))
    }
}

/// The array of no `elem`.
fn empty(elem: Ty) -> (Ty, Value) {
    let v = match elem {
        Ty::Fixed(IntTy::U8) => Value::Bytes(Vec::new()),
        _ => Value::Array(Vec::new()),
    };
    (Ty::Array(Len::Lit(0), Box::new(elem)), v)
}

fn named(n: &str, targs: &[(Ty, Span)]) -> Ty {
    Ty::Named(
        n.into(),
        None,
        targs.iter().map(|(t, _)| t.clone()).collect(),
    )
}
