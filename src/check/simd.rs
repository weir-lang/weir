//! Vector built-ins with no scalar counterpart (systems.md §18.2, design decision 71): splats,
//! lane access, comparisons to a `Mask`, selection, mask queries, reductions, and loads and
//! stores over slice views, proved by R-EntryFact or panicking at `[p]`.

use super::builtins::option_of;
use super::*;

/// What a vector operand checked as: its lane count (once known) and lane type.
#[derive(Clone, Copy)]
struct Vector {
    n: Option<u64>,
    lane: Lane,
}

/// Whether `n` lanes of `lane` make a well-formed vector type: a power-of-two lane count, at
/// most `SIMD_MAX_BYTES` bytes (W-Type).
pub(super) fn shape_ok(n: u64, lane: Lane) -> bool {
    n.is_power_of_two() && n * lane.bytes() <= SIMD_MAX_BYTES
}

impl<'p> Checker<'p> {
    /// `op`'s result, after checking the operand types `tys` (`check_value_op`) and, for loads,
    /// stores and lane access, the entry facts that prove their bounds (R-EntryFact).
    pub(super) fn simd_result(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: SimdOp,
        target: Option<(Ty, Span)>,
        tys: &[Ty],
        s: &BuiltinSite,
    ) -> Ty {
        let &BuiltinSite { args, span, .. } = s;
        let name = op.name();
        if tys.contains(&Ty::Error) {
            return Ty::Error;
        }
        let vector = |t: &Ty| match t {
            Ty::Simd(n, lane) => Some(Vector {
                n: n.value(),
                lane: *lane,
            }),
            _ => None,
        };
        let mask = |t: &Ty| match t {
            Ty::Mask(n, lane) => Some(Vector {
                n: n.value(),
                lane: *lane,
            }),
            _ => None,
        };
        let bad = |me: &mut Self, at: Span, what: &str, got: &Ty| {
            let msg = format!("`{name}` takes {what}, found `{got}`");
            me.err(Rule::Type, at, msg);
            Ty::Error
        };
        let at = |i: usize| args.get(i).map_or(span, |a| a.span);
        match op {
            SimdOp::Splat => match target {
                Some((t @ Ty::Simd(..), _)) => t,
                Some((t, s)) => bad(self, s, "a `Simd` type argument", &t),
                None => Ty::Error,
            },
            SimdOp::Lane | SimdOp::WithLane => {
                let Some(v) = vector(&tys[0]) else {
                    return bad(self, at(0), "a `Simd` vector", &tys[0]);
                };
                if let Some(n) = v.n {
                    let lane_bound = Require {
                        lhs: FactTerm {
                            path: vec!["k".into()],
                            ..FactTerm::default()
                        },
                        op: FactOp::Lt,
                        rhs: FactTerm {
                            offset: i128::from(n),
                            ..FactTerm::default()
                        },
                        span: Span::default(),
                    };
                    // Only the index is a term of the fact: the vector it reads is no term. It
                    // stands where no operand after it may write, the new lane's value included.
                    let from = self.settled_from(ctx, args).saturating_sub(1);
                    let site = (name, &["k"][..], std::slice::from_ref(&lane_bound));
                    self.check_entry_facts(ctx, flow, site, (&args[1..2], from), span);
                }
                match op {
                    SimdOp::Lane => v.lane.ty(),
                    _ => tys[0].clone(),
                }
            }
            SimdOp::Eq | SimdOp::Lt | SimdOp::Le | SimdOp::Gt | SimdOp::Ge => {
                match (vector(&tys[0]), &tys[0]) {
                    (Some(_), Ty::Simd(n, lane)) => Ty::Mask(n.clone(), *lane),
                    _ => bad(self, at(0), "two vectors of one `Simd` type", &tys[0]),
                }
            }
            SimdOp::Select => {
                let (Some(m), Some(v)) = (mask(&tys[0]), vector(&tys[1])) else {
                    let msg = "a `Mask` and two vectors of the `Simd` type it masks";
                    let got = if mask(&tys[0]).is_none() {
                        &tys[0]
                    } else {
                        &tys[1]
                    };
                    return bad(self, at(0), msg, got);
                };
                if m.n != v.n || m.lane != v.lane {
                    let msg = format!("`{name}`'s mask `{}` does not mask `{}`", tys[0], tys[1]);
                    self.err(Rule::Type, at(0), msg);
                    return Ty::Error;
                }
                tys[1].clone()
            }
            SimdOp::Any | SimdOp::All | SimdOp::Bits | SimdOp::First | SimdOp::Count => {
                if mask(&tys[0]).is_none() {
                    return bad(self, at(0), "a `Mask`", &tys[0]);
                }
                match op {
                    SimdOp::Bits => Ty::Fixed(IntTy::U64),
                    SimdOp::First => option_of(Ty::Fixed(IntTy::Usize)),
                    SimdOp::Count => Ty::Fixed(IntTy::Usize),
                    _ => Ty::Bool,
                }
            }
            SimdOp::ReduceAdd | SimdOp::ReduceMin | SimdOp::ReduceMax | SimdOp::Reverse => {
                let Some(v) = vector(&tys[0]) else {
                    return bad(self, at(0), "a `Simd` vector", &tys[0]);
                };
                match op {
                    SimdOp::Reverse => tys[0].clone(),
                    _ => v.lane.ty(),
                }
            }
            SimdOp::Lookup16 => {
                let byte = Lane::Int(IntTy::U8);
                let v = match vector(&tys[0]) {
                    Some(v) if v.lane == byte && v.n.is_none_or(|n| n >= 16) => v,
                    _ => return bad(self, at(0), "a `Simd[n] u8` with `n >= 16`", &tys[0]),
                };
                // One table for every 16 lanes, or one per 16 lanes.
                let lanes = |n: u64| n == 16 || v.n.is_none_or(|m| m == n);
                match vector(&tys[1]) {
                    Some(t) if t.lane == byte && t.n.is_none_or(lanes) => tys[0].clone(),
                    _ => {
                        let what = "a `Simd[16] u8` table or one of the indices' lane count";
                        bad(self, at(1), what, &tys[1])
                    }
                }
            }
            // Lane pairs multiplied and added into lanes twice as wide: two `i16` vectors into
            // `i32` lanes, or a `u8` one by an `i8` one into `i16` lanes, at `2n` lanes each.
            SimdOp::Madd | SimdOp::SaturatingMadd => {
                let (a, b, wide, what) = match op {
                    SimdOp::Madd => (IntTy::I16, IntTy::I16, IntTy::I32, "two `Simd[2n] i16`"),
                    _ => (
                        IntTy::U8,
                        IntTy::I8,
                        IntTy::I16,
                        "a `Simd[2n] u8` and a `Simd[2n] i8`",
                    ),
                };
                let pairs = |t: &Ty, it: IntTy| match vector(t) {
                    Some(Vector { n: Some(n), lane }) if lane == Lane::Int(it) && n >= 2 => Some(n),
                    _ => None,
                };
                let what = format!("{what} of one lane count (`n >= 1`)");
                match (pairs(&tys[0], a), pairs(&tys[1], b)) {
                    (Some(n), Some(m)) if n == m => Ty::Simd(Len::Lit(n / 2), Lane::Int(wide)),
                    (None, _) => bad(self, at(0), &what, &tys[0]),
                    _ => bad(self, at(1), &what, &tys[1]),
                }
            }
            // The operand's bytes, reread at the type argument's lanes.
            SimdOp::Bitcast => {
                if vector(&tys[0]).is_none() {
                    return bad(self, at(0), "a `Simd` vector", &tys[0]);
                }
                let (w, w_at) = match target {
                    Some((t @ Ty::Simd(..), s)) => (t, s),
                    Some((t, s)) => return bad(self, s, "a `Simd` type argument", &t),
                    None => return Ty::Error,
                };
                // An ill-formed vector type is reported as one already (W-Type), not again here.
                let size = |t: &Ty| {
                    vector(t).and_then(|x| {
                        x.n.filter(|&n| shape_ok(n, x.lane))
                            .map(|n| n * x.lane.bytes())
                    })
                };
                if let (Some(from), Some(to)) = (size(&tys[0]), size(&w))
                    && from != to
                {
                    let msg = format!(
                        "`{name}` keeps its operand's bytes: `{}` is {from} bytes, `{w}` {to}",
                        tys[0]
                    );
                    self.err(Rule::Type, w_at, msg);
                    return Ty::Error;
                }
                w
            }
            // A `Bytes[n]` is `n` `u8`s as `Array[n] u8` is (R-Bytes): a byte table's `const`.
            SimdOp::FromArray => {
                let lanes = match &tys[0] {
                    Ty::Array(n, t) => Lane::of(t).map(|lane| Ty::Simd(n.clone(), lane)),
                    Ty::Bytes(Some(n)) => Some(Ty::Simd(n.clone(), Lane::Int(IntTy::U8))),
                    _ => None,
                };
                let Some(v) = lanes else {
                    let want = "an `Array[n] T` of a lane type `T`, or a `Bytes[n]`";
                    return bad(self, at(0), want, &tys[0]);
                };
                if self.check_ty_wf_in(&v, Some(ctx), at(0)) {
                    v
                } else {
                    Ty::Error
                }
            }
            SimdOp::ToArray => match &tys[0] {
                Ty::Simd(n, lane) => Ty::Array(n.clone(), Box::new(lane.ty())),
                _ => bad(self, at(0), "a `Simd` vector", &tys[0]),
            },
            SimdOp::ReduceAnd | SimdOp::ReduceOr | SimdOp::ReduceXor => match vector(&tys[0]) {
                Some(Vector {
                    lane: Lane::Int(it),
                    ..
                }) => Ty::Fixed(it),
                _ => bad(self, at(0), "a `Simd` vector of integers", &tys[0]),
            },
            SimdOp::Load | SimdOp::Store => {
                let (vty, writes) = match op {
                    SimdOp::Load => match target {
                        Some((t @ Ty::Simd(..), _)) => (t, false),
                        Some((t, s)) => return bad(self, s, "a `Simd` type argument", &t),
                        None => return Ty::Error,
                    },
                    _ => (tys[2].clone(), true),
                };
                let Some(v) = vector(&vty) else {
                    return bad(self, at(2), "a `Simd` vector", &vty);
                };
                let elem = match &tys[0] {
                    Ty::Borrow(m, s, _) if !writes || m.is_mut() => match &**s {
                        Ty::Slice(_, e) => Some((**e).clone()),
                        _ => None,
                    },
                    _ => None,
                };
                let want = if writes {
                    "an `&mut Slice` view"
                } else {
                    "a `Slice` view"
                };
                let Some(elem) = elem else {
                    if matches!(&tys[0], Ty::Borrow(_, b, _) if matches!(**b, Ty::Bytes(_))) {
                        let want = format!(
                            "{want} ({BYTES_NOT_SLICE}; a byte view's lanes are `load_le<Simd[n] u8>(b, at)`'s)"
                        );
                        return bad(self, at(0), &want, &tys[0]);
                    }
                    return bad(self, at(0), want, &tys[0]);
                };
                if elem != v.lane.ty() {
                    let msg =
                        format!("`{name}` moves `{vty}`, whose lanes are not the view's `{elem}`");
                    self.err(Rule::Type, at(0), msg);
                    return Ty::Error;
                }
                if let Some(n) = v.n {
                    let bound = Require {
                        lhs: FactTerm {
                            path: vec!["i".into()],
                            offset: i128::from(n),
                            ..FactTerm::default()
                        },
                        op: FactOp::Le,
                        rhs: FactTerm {
                            path: vec!["s".into(), "len".into()],
                            ..FactTerm::default()
                        },
                        span: Span::default(),
                    };
                    // A store's vector is no term of the fact, but evaluating it may write one.
                    let from = self.settled_from(ctx, args);
                    let site = (name, &["s", "i"][..], std::slice::from_ref(&bound));
                    self.builtin_entry_facts(ctx, flow, s, site, (&args[..2], from));
                }
                if writes { Ty::Unit } else { vty }
            }
        }
    }
}
/// The type operand `i` of `op` is expected to have, from the type argument and the
/// operands `done` before it.
pub(super) fn simd_operand_hint(
    op: SimdOp,
    i: usize,
    target: Option<&Ty>,
    done: &[ExprInfo],
) -> Option<Ty> {
    let usize_t = Ty::Fixed(IntTy::Usize);
    let ty = |j: usize| done.get(j).map(|x| &x.ty);
    let first = ty(0);
    let vector = |t: Option<&Ty>| t.filter(|t| matches!(t, Ty::Simd(..))).cloned();
    let lane_of = |t: Option<&Ty>| match t {
        Some(Ty::Simd(_, l)) => Some(l.ty()),
        _ => None,
    };
    match (op, i) {
        (SimdOp::Splat, 0) => lane_of(target),
        (SimdOp::Lane | SimdOp::WithLane, 1) | (SimdOp::Load | SimdOp::Store, 1) => Some(usize_t),
        (SimdOp::WithLane, 2) => lane_of(first),
        (SimdOp::Eq | SimdOp::Lt | SimdOp::Le | SimdOp::Gt | SimdOp::Ge, 1) => vector(first),
        (SimdOp::Select, 2) => vector(ty(1)),
        _ => None,
    }
}
