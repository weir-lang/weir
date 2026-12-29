//! Vector built-ins (systems.md §18, design decision 71): the `Simd`/`Mask` operations with no
//! scalar counterpart, their operands typed from the vector types, and the methods
//! (`env::methods`) and `Simd::<T, N>::op` paths that spell them (surface.md §10). The scalar
//! built-ins a vector takes lane by lane are the operators' and the float methods' (`arith.rs`,
//! `calls.rs`).

use super::BodyLowerer;
use crate::surface::SRule;
use crate::surface::lower::ity::ITy;
use crate::surface::read::ast;
use crate::syntax::{Builtin, CapArg, Expr, ExprKind, FloatOp, IntTy, Lane, Len, SimdOp, Span};

/// A comparison operator's text and the method it is written as on vectors (`!=` has no mask
/// form: there is no mask negation).
pub(super) fn compare_method(op: ast::BinOp) -> (&'static str, &'static str) {
    match op {
        ast::BinOp::Lt => ("<", "simd_lt"),
        ast::BinOp::Le => ("<=", "simd_le"),
        ast::BinOp::Gt => (">", "simd_gt"),
        ast::BinOp::Ge => (">=", "simd_ge"),
        ast::BinOp::Ne => ("!=", "simd_eq"),
        _ => ("==", "simd_eq"),
    }
}

impl BodyLowerer<'_> {
    /// Whether `ty` is a `Simd` or `Mask` type.
    pub(super) fn is_vector(&self, ty: &ITy) -> bool {
        matches!(
            self.infer.shallow_resolve(ty),
            ITy::Simd(..) | ITy::Mask(..)
        )
    }

    /// `ty`'s lane type, when it is a `Simd` vector.
    pub(super) fn lane_ty(&self, ty: &ITy) -> Option<ITy> {
        self.vector_lane(ty).map(|l| ITy::from_ty(&l.ty()))
    }

    /// `S-Type` for the draft's sum names on the wrong lanes of a `Simd` receiver (`base`, its
    /// type through every `&`): an integer sum wraps, as `+%` does; a float sum does not.
    pub(super) fn check_reduce_name(&mut self, base: &ITy, m: &str, span: Span) {
        let ITy::Simd(_, lane) = base else {
            return;
        };
        let msg = match (m, lane) {
            ("reduce_add", Lane::Int(_)) => {
                "integer lanes sum wrapping: write `reduce_wrapping_add`"
            }
            ("reduce_wrapping_add", Lane::Float(_)) => {
                "float lanes do not wrap: write `reduce_add`"
            }
            _ => return,
        };
        self.err(SRule::Type, span, msg);
    }

    /// `v.max(w)` and `v.min(w)` on integer vectors, `[v, w]` the operands and `op` the comparison
    /// (`lane_pick`): `simd_select(simd_gt(v, w), v, w)`, each operand evaluated once, in order.
    /// Both backends make it the target's own instruction where it has one (systems.md §18.2).
    /// Any other number of operands is told as the float built-in's is.
    pub(super) fn lower_lane_pick(
        &mut self,
        op: SimdOp,
        operands: &[ast::Expr],
        targs: Option<&[ast::Ty]>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let ([v, w], None) = (operands, targs) else {
            let of = match op {
                SimdOp::Gt => FloatOp::Max,
                _ => FloatOp::Min,
            };
            return self.lower_builtin_call(
                Builtin::Float(of),
                targs,
                None,
                operands,
                span,
                expected,
            );
        };
        let is_var = |e: &Expr| matches!(e.kind, ExprKind::Var(_));
        let (l, ty) = self.lower_expr(v, None);
        // Evaluating a name changes no other; anything else may change `v`.
        let named = matches!(w.kind, ast::ExprKind::Name(_));
        let l = match named && is_var(&l) {
            true => l,
            false => self.bind_value_temp(l, &ty, v.span),
        };
        let (r, r_ty) = self.lower_expr(w, Some(&ty));
        self.infer.unify(&ty, &r_ty);
        let r = match is_var(&r) {
            true => r,
            false => self.bind_value_temp(r, &r_ty, w.span),
        };
        let ITy::Simd(n, lane) = self.infer.resolve(&ty) else {
            return self.error_node(span);
        };
        let call = |op: SimdOp, args| ExprKind::Call {
            callee: Builtin::Simd(op).name().to_string(),
            targs: Vec::new(),
            caps: Vec::new(),
            args,
        };
        let again = [
            self.mk(l.kind.clone(), l.span, ty.clone()),
            self.mk(r.kind.clone(), r.span, r_ty),
        ];
        let mask = self.mk(call(op, vec![l, r]), span, ITy::Mask(n, lane));
        let [l, r] = again;
        self.typed(call(SimdOp::Select, vec![mask, l, r]), span, ty)
    }

    /// A vector built-in's operands, each lowered against what the type argument and the
    /// operands before it fix, and its result type. `splat` and `load` make their type argument
    /// (else the expected type); `store` reads its own as its vector operand's type. A `load` or
    /// `store` takes the `Panic` §7 resolves (the `[p]` form, R-PanicSite) when `resolve_cap`
    /// and one is in scope; with none it is the proved form (R-EntryFact).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_simd_operands(
        &mut self,
        op: SimdOp,
        explicit_targs: Option<&[(ITy, Span)]>,
        resolve_cap: bool,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
        (core_targs, core_caps, core_args): (
            &mut Vec<(ITy, Span)>,
            &mut Vec<CapArg>,
            &mut Vec<Expr>,
        ),
    ) -> ITy {
        let made = matches!(
            op,
            SimdOp::Splat | SimdOp::Load | SimdOp::FromArray | SimdOp::Bitcast
        );
        let target = match explicit_targs {
            Some([(t, _)]) => Some(t.clone()),
            Some(_) => None,
            None if made => {
                let v = self.infer.fresh_var(span, true);
                self.unify_expected(expected, &v);
                *core_targs = vec![(v.clone(), span)];
                Some(v)
            }
            None => None,
        };
        // `store` takes its vector's type, `simd_from_array` its array's.
        if matches!(op, SimdOp::Store | SimdOp::FromArray) {
            core_targs.clear();
        }
        if resolve_cap
            && matches!(op, SimdOp::Load | SimdOp::Store)
            && let Ok(c) = self.resolve_panic_cap_quiet(span)
        {
            core_caps.push(c);
        }
        let usize_t = ITy::Fixed(IntTy::Usize);
        let mut tys: Vec<ITy> = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let exp = match (op, i) {
                (SimdOp::Splat, 0) => target.as_ref().and_then(|t| self.lane_ty(t)),
                (SimdOp::Lane | SimdOp::WithLane | SimdOp::Load | SimdOp::Store, 1) => {
                    Some(usize_t.clone())
                }
                // The array of the vector's lanes.
                (SimdOp::FromArray, 0) => {
                    match target.as_ref().map(|t| self.infer.shallow_resolve(t)) {
                        Some(ITy::Simd(n, lane)) => {
                            Some(ITy::Array(n.clone(), Box::new(ITy::from_ty(&lane.ty()))))
                        }
                        _ => None,
                    }
                }
                (SimdOp::WithLane, 2) => self.lane_ty(&tys[0]),
                (
                    SimdOp::Eq | SimdOp::Lt | SimdOp::Le | SimdOp::Gt | SimdOp::Ge | SimdOp::Madd,
                    1,
                ) => Some(tys[0].clone()),
                // The `i8` multipliers of a `u8` vector: its lane count.
                (SimdOp::SaturatingMadd, 1) => match self.infer.shallow_resolve(&tys[0]) {
                    ITy::Simd(n, _) => Some(ITy::Simd(n.clone(), Lane::Int(IntTy::I8))),
                    _ => None,
                },
                // The vectors a mask selects between have its lanes.
                (SimdOp::Select, 1) => {
                    expected
                        .cloned()
                        .or_else(|| match self.infer.shallow_resolve(&tys[0]) {
                            ITy::Mask(n, lane) => Some(ITy::Simd(n.clone(), *lane)),
                            _ => None,
                        })
                }
                (SimdOp::Select, 2) => Some(tys[1].clone()),
                (SimdOp::Store, 2) => target.clone(),
                _ => None,
            };
            let (e, t) = self.lower_expr(a, exp.as_ref());
            if let Some(want) = &exp {
                self.infer.unify(want, &t);
            }
            core_args.push(e);
            tys.push(self.infer.resolve(&t));
        }
        let first = tys.first().cloned().unwrap_or(ITy::Error);
        match op {
            SimdOp::Splat | SimdOp::Load | SimdOp::Bitcast => {
                target.map_or(ITy::Error, |t| self.infer.resolve(&t))
            }
            SimdOp::Lane
            | SimdOp::ReduceAdd
            | SimdOp::ReduceMin
            | SimdOp::ReduceMax
            | SimdOp::ReduceAnd
            | SimdOp::ReduceOr
            | SimdOp::ReduceXor => self.lane_ty(&first).unwrap_or(ITy::Error),
            SimdOp::WithLane | SimdOp::Reverse | SimdOp::Lookup16 => first,
            SimdOp::FromArray => {
                let lane = match &first {
                    ITy::Array(n, t) => match self.infer.shallow_resolve(t) {
                        ITy::Fixed(it) => Some((n.clone(), Lane::Int(*it))),
                        ITy::Float(ft) => Some((n.clone(), Lane::Float(*ft))),
                        _ => None,
                    },
                    _ => None,
                };
                let Some((n, lane)) = lane else {
                    return ITy::Error;
                };
                let v = ITy::Simd(n, lane);
                if let Some(t) = &target
                    && !self.infer.unify(t, &v)
                {
                    let msg = format!(
                        "`Simd::from_array` makes a `{}` from this array, but its type here is `{}`",
                        self.infer.zonk_lossy(&v),
                        self.infer.zonk_lossy(t)
                    );
                    self.err(SRule::Type, span, msg);
                    return ITy::Error;
                }
                v
            }
            SimdOp::ToArray => match first {
                ITy::Simd(n, lane) => {
                    let a = ITy::Array(n, Box::new(ITy::from_ty(&lane.ty())));
                    // A `[u8; N]` expected is `Bytes[N]`, which Core takes `u8` lanes as.
                    if let Some(e) = expected
                        && matches!(self.infer.shallow_resolve(e), ITy::Array(..))
                        && !self.infer.unify(e, &a)
                    {
                        let msg = format!(
                            "`to_array` makes a `{}` from this vector, but its type here is `{}`",
                            self.infer.zonk_lossy(&a),
                            self.infer.zonk_lossy(e)
                        );
                        self.err(SRule::Type, span, msg);
                        return ITy::Error;
                    }
                    a
                }
                _ => ITy::Error,
            },
            SimdOp::Eq | SimdOp::Lt | SimdOp::Le | SimdOp::Gt | SimdOp::Ge => match first {
                ITy::Simd(n, lane) => ITy::Mask(n, lane),
                _ => ITy::Error,
            },
            // Half the lanes, twice as wide.
            SimdOp::Madd | SimdOp::SaturatingMadd => {
                let wide = if op == SimdOp::Madd {
                    IntTy::I32
                } else {
                    IntTy::I16
                };
                match first {
                    ITy::Simd(n, _) => n
                        .value()
                        .map_or(ITy::Error, |n| ITy::Simd(Len::Lit(n / 2), Lane::Int(wide))),
                    _ => ITy::Error,
                }
            }
            SimdOp::Select => tys.get(1).cloned().unwrap_or(ITy::Error),
            SimdOp::Any | SimdOp::All => ITy::Bool,
            SimdOp::Bits => ITy::Fixed(IntTy::U64),
            SimdOp::First => ITy::option(usize_t),
            SimdOp::Count => usize_t,
            SimdOp::Store => ITy::Unit,
        }
    }
}
