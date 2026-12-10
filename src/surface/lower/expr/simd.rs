//! Vector built-ins (systems.md §18, design decision 71): the `Simd`/`Mask` operations with no
//! scalar counterpart, their operands typed from the vector types, and the methods and
//! `Simd::<T, N>::op` paths that spell them (surface.md §10). The scalar built-ins a vector
//! takes lane by lane are the operators' and the float methods' (`arith.rs`, `calls.rs`).

use super::BodyLowerer;
use crate::surface::lower::ity::ITy;
use crate::surface::{SRule, ast};
use crate::syntax::{CapArg, Expr, IntTy, Lane, Len, SimdOp, Span};

/// The vector built-in method `m` spells on a `Simd` receiver (`mask`: a `Mask` one), with the
/// receiver first.
pub(super) fn vector_method(m: &str, mask: bool) -> Option<SimdOp> {
    Some(match (mask, m) {
        (false, "lane") => SimdOp::Lane,
        (false, "with_lane") => SimdOp::WithLane,
        (false, "simd_eq") => SimdOp::Eq,
        (false, "simd_lt") => SimdOp::Lt,
        (false, "simd_le") => SimdOp::Le,
        (false, "simd_gt") => SimdOp::Gt,
        (false, "simd_ge") => SimdOp::Ge,
        (false, "reduce_add" | "reduce_wrapping_add") => SimdOp::ReduceAdd,
        (false, "reduce_min") => SimdOp::ReduceMin,
        (false, "reduce_max") => SimdOp::ReduceMax,
        (false, "reduce_and") => SimdOp::ReduceAnd,
        (false, "reduce_or") => SimdOp::ReduceOr,
        (false, "reduce_xor") => SimdOp::ReduceXor,
        (false, "reverse") => SimdOp::Reverse,
        (false, "lookup16") => SimdOp::Lookup16,
        (false, "madd") => SimdOp::Madd,
        (false, "saturating_madd") => SimdOp::SaturatingMadd,
        (false, "to_array") => SimdOp::ToArray,
        (false, "bitcast") => SimdOp::Bitcast,
        (true, "select") => SimdOp::Select,
        (true, "any") => SimdOp::Any,
        (true, "all") => SimdOp::All,
        (true, "to_bits") => SimdOp::Bits,
        (true, "first_set") => SimdOp::First,
        (true, "count") => SimdOp::Count,
        _ => return None,
    })
}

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
                // A `lookup16` table takes no expected type: its lane count, 16 or the
                // indices', is its own.
                (SimdOp::WithLane | SimdOp::Reverse | SimdOp::Lookup16, 0) => expected.cloned(),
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
                    // A `[u8; N]` that is no literal (a `const` byte table) is `Bytes[N]`.
                    ITy::Bytes(Some(n)) => Some((n.clone(), Lane::Int(IntTy::U8))),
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
