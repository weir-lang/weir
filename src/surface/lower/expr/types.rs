//! Judgements on inference types that a body's lowering asks of any form (surface.md §8): a
//! generic callee instantiated at one use, numeric and vector classification, what an
//! indexed or sliced operand is, and the built-in a method names on a type. No syntax is
//! lowered here.

use std::collections::HashMap;

use super::BodyLowerer;
use crate::surface::lower::env::methods::{
    BYTE_VIEW_METHODS, atomic_method, float_method, int_method, int_receiver_method, lane_pick,
    receiver_builtin, vector_method,
};
use crate::surface::lower::env::subst_for;
use crate::surface::lower::infer::subst_regions;
use crate::surface::lower::ity::{IRegion, ISubst, ITy, Subst};
use crate::surface::read::ast;
use crate::syntax::{
    AMBIENT, AtomicOp, Builtin, BytesOp, Lane, Len, Mutability, ParamSort, SimdOp, Span, Ty,
    TypeParam,
};

/// What a peeked operand is: its shape behind at most one borrow (`borrow`: the borrow's
/// mutability), which picks the built-in a method, index or range on it lowers to; `bytes`:
/// a buffer's, slice's or array's elements are known `u8`, whose element reads and writes,
/// ranges and byte methods are the byte built-ins over its view (R-Bytes). `above`: the borrows
/// around that one, `1` of a `&&[T]`, whose shape is `Other`.
#[derive(Clone)]
pub(super) struct View {
    pub(super) borrow: Option<bool>,
    pub(super) shape: Shape,
    pub(super) bytes: bool,
    pub(super) above: usize,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Shape {
    /// std's `Buf<T>`; `copy_elem`: `T` is known `copy`.
    Buf {
        copy_elem: bool,
    },
    Slice,
    /// An inline array `[T; N]` (R-Array); `copy_elem`: `T` is known `copy`.
    Array {
        copy_elem: bool,
        len: Len,
    },
    Str,
    Atomic,
    Mutex,
    /// std's `Range<T>` or `RangeInclusive<T>` (`inclusive`) of an integer type.
    Range {
        inclusive: bool,
    },
    Other,
}

/// The Core W name of `std::buf::Buf` (decision 2320).
pub(crate) const BUF: &str = "Buf__std__buf";

/// The Core W names of `std::iter`'s `Range` and `RangeInclusive`.
const RANGE: &str = "Range__std__iter";
const RANGE_INCLUSIVE: &str = "RangeInclusive__std__iter";

impl View {
    /// A `Buf<T>` or `[T]`: elements and ranges go through `std::buf`'s methods or
    /// `std::slice`'s functions.
    pub(super) fn is_view(&self) -> bool {
        matches!(self.shape, Shape::Buf { .. } | Shape::Slice)
    }

    /// An inline array `[T; N]` (a byte array among them), through at most one borrow.
    pub(super) fn is_array(&self) -> bool {
        matches!(self.shape, Shape::Array { .. })
    }

    /// A byte view `&[u8]` (`&mut [u8]`) or a byte array `[u8; N]`, through at most one borrow.
    pub(super) fn is_bytes(&self) -> bool {
        self.bytes && matches!(self.shape, Shape::Slice | Shape::Array { .. })
    }
}

/// A generic callee instantiated at one use: its type arguments, their substitution, and the
/// region variables its `_`, `caller` and region parameters (`rparams`) stand for.
pub(super) struct Inst {
    pub(super) targs: Vec<(ITy, Span)>,
    pub(super) sub: ISubst,
    pub(super) rmap: HashMap<String, IRegion>,
    pub(super) rparams: Vec<String>,
}

impl Inst {
    /// `ty`, written in the callee's signature, at this instance.
    pub(super) fn ty(&self, ty: &Ty) -> ITy {
        self.ity(&ITy::from_ty(ty))
    }

    /// `ty`, a type in the callee's terms, at this instance: its own regions first, since a type
    /// argument is in the caller's terms, whose `r` is not the callee's.
    pub(super) fn ity(&self, ty: &ITy) -> ITy {
        let ty = subst_regions(ty, &self.rmap);
        match self.sub.is_empty() {
            true => ty,
            false => ty.subst_ty(&self.sub),
        }
    }
}

/// What a built-in method call `x.m(…)` lowers to, `x` first (surface.md §10).
pub(super) enum MethodBuiltin {
    Call(Builtin),
    /// `max` or `min` of integer vectors, by this comparison of their lanes.
    Pick(SimdOp),
    /// `std::buf`'s method `m` on a `Buf`, or the field `len` of a `Buf` or `Slice`.
    Buf,
    /// `l.with_lock(&m, f)` on a `Mutex`.
    WithLock,
}

/// How a built-in method takes its receiver `x`: as it is (`None`), read through every `&`
/// (`Value`), or borrowed unless it is a borrow already (`Shared`, `Mut`).
pub(super) type RecvPass = Option<ast::RecvKind>;

impl BodyLowerer<'_> {
    pub(super) fn fresh_targs(&mut self, n: usize, span: Span) -> Vec<(ITy, Span)> {
        (0..n)
            .map(|_| (self.infer.fresh_var(span, true), span))
            .collect()
    }

    /// Instantiates `tparams` at `targs`, with fresh region variables for the callee's `_`,
    /// `caller` and region parameters, so R-Home pairs unify.
    pub(super) fn instantiate(&mut self, tparams: &[TypeParam], targs: Vec<(ITy, Span)>) -> Inst {
        let targ_tys: Vec<ITy> = targs.iter().map(|(t, _)| t.clone()).collect();
        let sub = ISubst::new(subst_for(tparams, &targ_tys));
        let ambient = self.caps.ambient_region();
        let amb_var = self.infer.fresh_reg(ambient);
        let mut rmap = HashMap::from([
            (AMBIENT.to_string(), amb_var.clone()),
            (crate::syntax::CALLER.to_string(), amb_var),
        ]);
        let mut rparams = Vec::new();
        for tp in tparams
            .iter()
            .filter(|tp| tp.bound.sort == ParamSort::Region)
        {
            rparams.push(tp.name.clone());
            rmap.insert(tp.name.clone(), self.infer.fresh_reg(ambient));
        }
        Inst {
            targs,
            sub,
            rmap,
            rparams,
        }
    }

    /// Whether `ty` is `f32`, `f64` or an unsuffixed float literal's type.
    pub(super) fn is_float(&self, ty: &ITy) -> bool {
        matches!(self.infer.shallow_resolve(ty), ITy::Float(_)) || self.infer.is_float_literal(ty)
    }

    /// Whether `ty` is a float type or a vector of floats, which the float built-ins take lane by
    /// lane (systems.md §18.2).
    pub(super) fn is_float_lanes(&self, ty: &ITy) -> bool {
        self.is_float(ty) || matches!(self.vector_lane(ty), Some(Lane::Float(_)))
    }

    /// Whether `ty` is a fixed-width integer, an unsolved integer literal's type or a vector of
    /// integers: the receivers the integer method built-ins are chosen by (surface.md §10). An
    /// open variable that is no literal's is none of them.
    pub(super) fn is_int_lanes(&self, ty: &ITy) -> bool {
        self.infer.is_literal(ty)
            || matches!(self.infer.shallow_resolve(ty), ITy::Fixed(_))
            || matches!(self.vector_lane(ty), Some(Lane::Int(_)))
    }

    /// The lanes of `ty` when it is a `Simd` vector.
    pub(super) fn vector_lane(&self, ty: &ITy) -> Option<Lane> {
        match self.infer.shallow_resolve(ty) {
            ITy::Simd(_, lane) => Some(*lane),
            _ => None,
        }
    }

    /// What `base` is, through at most one borrow, by peeking at it: its shape picks the built-in
    /// an index or range on it lowers to. Kept once its type is known (`seen`).
    pub(super) fn view_of(&mut self, base: &ast::Expr) -> View {
        if let Some(v) = self.seen(base, |s| match s {
            super::Seen::View(v) => Some(v.clone()),
            _ => None,
        }) {
            return v;
        }
        let (view, known) = self.peek(base, |bl, ty| {
            (bl.view_of_ty(ty), !bl.infer.has_unsolved(ty))
        });
        if known {
            self.see(base, super::Seen::View(view.clone()));
        }
        view
    }

    /// What a value of type `ty` is, through at most one borrow.
    pub(super) fn view_of_ty(&self, ty: &ITy) -> View {
        let (borrow, inner) = match self.infer.shallow_resolve(ty) {
            ITy::Borrow(m, t, _) => (Some(m.is_mut()), self.infer.shallow_resolve(t)),
            other => (None, other),
        };
        let u8_elems = |t: &ITy| {
            let t = self.infer.shallow_resolve(t);
            t.is_u8() || self.infer.literal_default(t).is_some_and(|d| d.is_u8())
        };
        let mut bytes = false;
        let mut above = 0;
        let mut under = inner;
        while let ITy::Borrow(_, t, _) = under {
            above += 1;
            under = self.infer.shallow_resolve(t);
        }
        let shape = match inner {
            ITy::Named(n, _, args) if n == BUF => {
                bytes = args.first().is_some_and(u8_elems);
                Shape::Buf {
                    copy_elem: args.first().is_some_and(|t| self.ity_is_copy(t)),
                }
            }
            ITy::Slice(t) => {
                bytes = u8_elems(t);
                Shape::Slice
            }
            ITy::Array(n, t) => {
                bytes = u8_elems(t);
                Shape::Array {
                    copy_elem: self.ity_is_copy(t),
                    len: n.clone(),
                }
            }
            ITy::Named(n, _, args) if matches!(&**n, RANGE | RANGE_INCLUSIVE) => {
                let counts = args.first().is_some_and(|t| {
                    let t = self.infer.shallow_resolve(t);
                    matches!(t, ITy::Int | ITy::Fixed(_)) || self.infer.is_literal(t)
                });
                match counts {
                    true => Shape::Range {
                        inclusive: &**n == RANGE_INCLUSIVE,
                    },
                    false => Shape::Other,
                }
            }
            ITy::Str => Shape::Str,
            ITy::Atomic(_) => Shape::Atomic,
            ITy::Mutex(_) => Shape::Mutex,
            _ => Shape::Other,
        };
        View {
            borrow,
            shape,
            bytes,
            above,
        }
    }

    /// The element type of a `Buf<T>`, a `[T]` or a `[T; N]` of type `ty`, through at most
    /// one borrow.
    pub(super) fn view_elem(&self, ty: &ITy) -> Option<ITy> {
        let inner = match self.infer.shallow_resolve(ty) {
            ITy::Borrow(_, t, _) => self.infer.shallow_resolve(t),
            other => other,
        };
        match inner {
            ITy::Named(n, _, args) if n == BUF => Some(args.first().cloned().unwrap_or(ITy::Error)),
            ITy::Slice(t) | ITy::Array(_, t) => Some((**t).clone()),
            _ => None,
        }
    }

    /// The innermost borrow of `ty` when it is a shared borrow of an unsized view (`&[T]`, a
    /// byte view among them): the type a trait method on such a receiver is looked up at
    /// (decision 4033).
    pub(super) fn innermost_shared_unsized(&self, ty: &ITy) -> Option<ITy> {
        let mut cur = self.infer.shallow_resolve(ty).clone();
        loop {
            let ITy::Borrow(m, inner, _) = &cur else {
                return None;
            };
            let inner_ty = self.infer.shallow_resolve(inner).clone();
            match inner_ty {
                ITy::Slice(_) if *m == Mutability::Shared => return Some(cur),
                ITy::Borrow(..) => cur = inner_ty,
                _ => return None,
            }
        }
    }

    /// The built-in a method call `x.m(…)` names on a receiver of type `ty` (surface.md §10), and
    /// how `x` is passed to it; `None` leaves `m` to the methods of `x`'s type. The integer,
    /// vector and float methods are chosen through every `&`, the byte, buffer, lock and atomic
    /// ones through at most one.
    pub(super) fn builtin_method(&self, ty: &ITy, m: &str) -> Option<(MethodBuiltin, RecvPass)> {
        let mut base = self.infer.shallow_resolve(ty);
        while let ITy::Borrow(_, inner, _) = base {
            base = self.infer.shallow_resolve(inner);
        }
        let read = |b| Some((MethodBuiltin::Call(b), Some(ast::RecvKind::Value)));
        let lent = matches!(self.infer.shallow_resolve(ty), ITy::Borrow(..));
        if let Some(b) = receiver_builtin(m, base) {
            // A conversion reads its number through every `&`, as the integer methods do.
            if lent && matches!(b, Builtin::Convert(_)) {
                return read(b);
            }
            return Some((MethodBuiltin::Call(b), None));
        }
        if let Some(b) = int_method(m)
            && (self.is_int_lanes(base) || int_receiver_method(b) && matches!(base, ITy::Int))
        {
            return read(b);
        }
        if let ITy::Simd(..) | ITy::Mask(..) = base
            && let Some(op) = vector_method(m, matches!(base, ITy::Mask(..)))
        {
            return read(Builtin::Simd(op));
        }
        if let ITy::Simd(_, Lane::Int(_)) = base
            && let Some(op) = lane_pick(m)
        {
            return Some((MethodBuiltin::Pick(op), Some(ast::RecvKind::Value)));
        }
        if let Some(op) = float_method(m)
            && self.is_float_lanes(base)
        {
            return read(Builtin::Float(op));
        }
        // A byte built-in takes a `Str` itself, and a view borrowed as its first parameter is;
        // a `Str` (`copy`) behind `&` is read through them (`w.len()` on `w: &Str`).
        let bytes = |op: BytesOp| {
            let pass = match op.signature().0.first() {
                Some(Ty::Borrow(Mutability::Mut, ..)) => Some(ast::RecvKind::Mut),
                Some(Ty::Borrow(..)) => Some(ast::RecvKind::Shared),
                _ => Some(ast::RecvKind::Value),
            };
            Some((MethodBuiltin::Call(Builtin::Bytes(op)), pass))
        };
        let (shared, mutable) = (Some(ast::RecvKind::Shared), Some(ast::RecvKind::Mut));
        let view = self.view_of_ty(ty);
        let on = |on_str: bool| {
            (BYTE_VIEW_METHODS.iter())
                .find(|&&(name, s, _)| name == m && s == on_str)
                .and_then(|&(_, _, op)| bytes(op))
        };
        match (m, view.shape.clone()) {
            ("len", Shape::Slice) if view.is_bytes() => bytes(BytesOp::Len),
            ("len", Shape::Buf { .. } | Shape::Slice) => Some((MethodBuiltin::Buf, None)),
            ("swap" | "insert" | "remove" | "swap_remove", Shape::Buf { .. }) => {
                Some((MethodBuiltin::Buf, mutable))
            }
            (_, Shape::Str) => on(true),
            _ if view.is_bytes() => on(false),
            ("with_lock", Shape::Mutex) => Some((MethodBuiltin::WithLock, shared)),
            (_, Shape::Atomic) => atomic_method(m).map(|b| match b {
                Builtin::Atomic(AtomicOp::IntoInner) => (MethodBuiltin::Call(b), None),
                _ => (MethodBuiltin::Call(b), shared),
            }),
            _ => None,
        }
    }
}
