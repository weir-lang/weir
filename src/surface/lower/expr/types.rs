//! Judgements on inference types that a body's lowering asks of any form (surface.md §8): a
//! generic callee instantiated at one use, numeric and vector classification, and what an
//! indexed or sliced operand is. No syntax is lowered here.

use std::collections::HashMap;

use super::BodyLowerer;
use crate::surface::ast;
use crate::surface::lower::env::subst_for;
use crate::surface::lower::infer::subst_regions;
use crate::surface::lower::ity::{IRegion, ISubst, ITy, Subst};
use crate::syntax::{AMBIENT, Lane, Len, ParamSort, Span, Ty, TypeParam};

/// What a peeked operand is: its shape behind at most one borrow (`borrow`: the borrow's
/// mutability), which picks the built-in a method, index or range on it lowers to; `bytes`:
/// a buffer's, slice's or array's elements are known `u8`, whose element reads and writes,
/// ranges and byte methods are the byte built-ins over its view (R-Bytes).
#[derive(Clone)]
pub(super) struct View {
    pub(super) borrow: Option<bool>,
    pub(super) shape: Shape,
    pub(super) bytes: bool,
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
    Other,
}

/// The Core W name of `std::buf::Buf` (decision 2320).
pub(crate) const BUF: &str = "Buf__std__buf";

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

    /// `ty`, a type in the callee's terms, at this instance.
    pub(super) fn ity(&self, ty: &ITy) -> ITy {
        if self.sub.is_empty() {
            return subst_regions(ty, &self.rmap);
        }
        subst_regions(&ty.subst_ty(&self.sub), &self.rmap)
    }
}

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
            ITy::Str => Shape::Str,
            ITy::Atomic(_) => Shape::Atomic,
            ITy::Mutex(_) => Shape::Mutex,
            _ => Shape::Other,
        };
        View {
            borrow,
            shape,
            bytes,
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
}
