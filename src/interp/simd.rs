//! Vector values (systems.md §18, design decision 71): every lane-wise operation is the scalar
//! one run lane by lane, so a vector program's run is its lanes' runs; reductions add in the
//! fixed pairwise order the native lowering uses.

use super::arith::checked_eval;
use super::bytes::{lane_from_le, lane_le};
use super::*;
use crate::float;

/// Whether built-in `name` takes vectors lane by lane (`Sig::lanes`), as the checker admits it.
pub(super) fn lanewise(name: Builtin) -> bool {
    name.spec().sig.is_some_and(|s| s.lanes)
}

/// A float lane's bits.
fn bits(x: i128) -> u64 {
    x as u64
}

/// The lanes of a vector operand.
fn lanes<'p>(v: &Value<'p>) -> R<(Lane, Rc<[i128]>)> {
    match v {
        Value::Simd(l, xs) => Ok((*l, xs.clone())),
        _ => ill("a vector operand is not a `Simd`"),
    }
}

/// A scalar lane as a value of its type.
fn scalar<'p>(lane: Lane, x: i128) -> Value<'p> {
    match lane {
        Lane::Int(it) => Value::Fixed(it, x),
        Lane::Float(ft) => Value::Float(ft, bits(x)),
    }
}

/// A scalar of lane type `lane` as a lane.
fn lane_of(lane: Lane, v: &Value<'_>) -> R<i128> {
    match (lane, v) {
        (Lane::Int(it), Value::Fixed(_, x)) => Ok(it.wrap(*x)),
        (Lane::Int(it), Value::Int(x)) => Ok(it.wrap(i128::from(*x))),
        (Lane::Float(_), Value::Float(_, b)) => Ok(i128::from(*b)),
        _ => ill("a lane is not of the vector's lane type"),
    }
}

/// IEEE or integer order of two lanes; `None` when unordered (a NaN).
fn order(lane: Lane, a: i128, b: i128) -> Option<std::cmp::Ordering> {
    match lane {
        Lane::Int(_) => Some(a.cmp(&b)),
        Lane::Float(ft) => float::compare(ft, bits(a), bits(b)),
    }
}

/// Reduces `xs` pairwise: lane `k` with lane `k + n/2`, halving until one lane is left, the
/// order a vector unit adds in (systems.md §18.2).
fn pairwise(xs: &[i128], f: &dyn Fn(i128, i128) -> i128) -> i128 {
    let mut v = xs.to_vec();
    while v.len() > 1 {
        let h = v.len() / 2;
        v = (0..h).map(|k| f(v[k], v[k + h])).collect();
    }
    v[0]
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A scalar built-in on vector operands, lane by lane; a trapping one panics at the lowest
    /// lane that traps, with the scalar's message. A scalar operand (a shift's one amount) is
    /// every lane's; a proved shift whose amount is out of range violates the `fact` monitor.
    pub(super) fn simd_lanewise(
        &mut self,
        name: Builtin,
        caps: Vec<Id>,
        vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let (lane, n) = match &vals[0] {
            Value::Simd(l, xs) => (*l, xs.len()),
            _ => return ill("a vector operand is not a `Simd`"),
        };
        let params = name.spec().sig.map_or(&[][..], |s| s.params);
        let ops: Vec<(Lane, Rc<[i128]>)> = (vals.iter().enumerate())
            .map(|(i, v)| match v {
                Value::Simd(..) => lanes(v),
                x if params.get(i).is_some_and(|p| p.amount()) => {
                    Ok((lane, vec![lane_of(lane, x)?; n].into()))
                }
                _ => ill("a vector operand is not a `Simd`"),
            })
            .collect::<R<_>>()?;
        if ops.iter().any(|(l, xs)| *l != lane || xs.len() != n) {
            return ill("vector operands of different types");
        }
        let at = |i: usize, k: usize| ops[i].1[k];
        let mut out = Vec::with_capacity(n);
        let mut mask = Vec::new();
        for k in 0..n {
            let r = match (name, lane) {
                (Builtin::Float(op), Lane::Float(ft)) => {
                    let xs: Vec<u64> = (0..ops.len()).map(|i| bits(at(i, k))).collect();
                    match float::apply(op, ft, &xs) {
                        float::Out::Float(b) => i128::from(b),
                        float::Out::Bool(b) => {
                            mask.push(b);
                            continue;
                        }
                        float::Out::Bits(_) => return ill("`fto_bits` of a vector"),
                    }
                }
                (Builtin::BitNot, Lane::Int(it)) => it.wrap(!at(0, k)),
                (Builtin::Bits(op), Lane::Int(it)) => {
                    let n = if name.spec().arity == 2 { at(1, k) } else { 0 };
                    op.apply(it, at(0, k), n)
                }
                (Builtin::BitAnd, Lane::Int(it)) => it.wrap(at(0, k) & at(1, k)),
                (Builtin::BitOr, Lane::Int(it)) => it.wrap(at(0, k) | at(1, k)),
                (Builtin::BitXor, Lane::Int(it)) => it.wrap(at(0, k) ^ at(1, k)),
                (Builtin::SaturatingAdd, Lane::Int(it)) => at(0, k)
                    .saturating_add(at(1, k))
                    .clamp(it.min_val(), it.max_val()),
                (Builtin::SaturatingSub, Lane::Int(it)) => at(0, k)
                    .saturating_sub(at(1, k))
                    .clamp(it.min_val(), it.max_val()),
                (Builtin::SaturatingMul, Lane::Int(it)) => at(0, k)
                    .saturating_mul(at(1, k))
                    .clamp(it.min_val(), it.max_val()),
                (_, Lane::Int(it)) => {
                    let Some(op) = name.arith() else {
                        return ill(format!("`{name}` does not take vectors"));
                    };
                    match checked_eval(op, it, at(0, k), at(1, k)) {
                        Ok(r) => r,
                        Err(msg) if matches!(name, Builtin::Proved(_)) => {
                            return viol(
                                Monitor::Fact,
                                format!("`{name}`: {msg} the facts ruled out"),
                            );
                        }
                        Err(msg) => return self.trigger_panic(&caps, msg, env),
                    }
                }
                _ => return ill(format!("`{name}` does not take these lanes")),
            };
            out.push(r);
        }
        if mask.len() == n {
            return Ok(Mode::Ret(Value::Mask(lane, mask.into())));
        }
        Ok(Mode::Ret(Value::Simd(lane, out.into())))
    }

    /// `+%`, `-%`, `*%` on two integer vectors, lane by lane.
    pub(super) fn simd_wrap(&self, op: BinOp, a: &Value<'p>, b: &Value<'p>) -> R<Value<'p>> {
        let ((la, xs), (lb, ys)) = (lanes(a)?, lanes(b)?);
        let Lane::Int(it) = la else {
            return ill("wrapping arithmetic on float lanes");
        };
        if la != lb || xs.len() != ys.len() {
            return ill("vector operands of different types");
        }
        let f = |x: i128, y: i128| match op {
            BinOp::WrapAdd => it.wrap(x + y),
            BinOp::WrapSub => it.wrap(x - y),
            _ => it.wrap(x.wrapping_mul(y)),
        };
        let out: Rc<[i128]> = xs.iter().zip(ys.iter()).map(|(x, y)| f(*x, *y)).collect();
        Ok(Value::Simd(la, out))
    }

    /// A vector built-in with no scalar counterpart (systems.md §18.2).
    pub(super) fn simd_op(
        &mut self,
        op: SimdOp,
        targs: &'p [(Ty, Span)],
        caps: Vec<Id>,
        mut vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let name = op.name();
        let target = || match targs.first().map(|(t, _)| subst_ty_env(t, &env)).as_deref() {
            Some(Ty::Simd(n, lane)) => match n.value() {
                Some(n) => Ok((n as usize, *lane)),
                None => ill(format!("`{name}`'s lane count has no value")),
            },
            _ => ill(format!("`{name}` takes a `Simd` type argument")),
        };
        let ret = |v: Value<'p>| Ok(Mode::Ret(v));
        match op {
            SimdOp::Splat => {
                let (n, lane) = target()?;
                let x = lane_of(lane, &vals[0])?;
                ret(Value::Simd(lane, vec![x; n].into()))
            }
            SimdOp::Lane | SimdOp::WithLane => {
                let (lane, xs) = lanes(&vals[0])?;
                let k = match &vals[1] {
                    Value::Fixed(_, k) => *k,
                    _ => return ill(format!("`{name}`'s lane index is not a `usize`")),
                };
                let Some(k) = usize::try_from(k).ok().filter(|k| *k < xs.len()) else {
                    return viol(
                        Monitor::Fact,
                        format!(
                            "`{name}`: lane {k} of {}, which its entry facts ruled out",
                            xs.len()
                        ),
                    );
                };
                if op == SimdOp::Lane {
                    return ret(scalar(lane, xs[k]));
                }
                let mut ys = xs.to_vec();
                ys[k] = lane_of(lane, &vals[2])?;
                ret(Value::Simd(lane, ys.into()))
            }
            SimdOp::Eq | SimdOp::Lt | SimdOp::Le | SimdOp::Gt | SimdOp::Ge => {
                use std::cmp::Ordering::*;
                let ((lane, xs), (lb, ys)) = (lanes(&vals[0])?, lanes(&vals[1])?);
                if lane != lb || xs.len() != ys.len() {
                    return ill("vector operands of different types");
                }
                let m: Rc<[bool]> = (xs.iter().zip(ys.iter()))
                    .map(|(x, y)| {
                        let c = order(lane, *x, *y);
                        match op {
                            SimdOp::Eq => c == Some(Equal),
                            SimdOp::Lt => c == Some(Less),
                            SimdOp::Le => matches!(c, Some(Less | Equal)),
                            SimdOp::Gt => c == Some(Greater),
                            _ => matches!(c, Some(Greater | Equal)),
                        }
                    })
                    .collect();
                ret(Value::Mask(lane, m))
            }
            SimdOp::Select => {
                let Value::Mask(_, m) = &vals[0] else {
                    return ill("`simd_select`'s first operand is not a `Mask`");
                };
                let ((lane, xs), (lb, ys)) = (lanes(&vals[1])?, lanes(&vals[2])?);
                if lane != lb || xs.len() != ys.len() || m.len() != xs.len() {
                    return ill("`simd_select`'s mask and vectors have different lane counts");
                }
                let out: Rc<[i128]> = (0..xs.len())
                    .map(|k| if m[k] { xs[k] } else { ys[k] })
                    .collect();
                ret(Value::Simd(lane, out))
            }
            SimdOp::Any | SimdOp::All | SimdOp::Bits | SimdOp::First | SimdOp::Count => {
                let Value::Mask(_, m) = &vals[0] else {
                    return ill(format!("`{name}` takes a `Mask`"));
                };
                match op {
                    SimdOp::Any => ret(Value::Bool(m.iter().any(|b| *b))),
                    SimdOp::All => ret(Value::Bool(m.iter().all(|b| *b))),
                    SimdOp::Bits => {
                        let b = (m.iter().enumerate())
                            .fold(0u64, |acc, (k, b)| acc | (u64::from(*b) << k));
                        ret(Value::Fixed(IntTy::U64, i128::from(b)))
                    }
                    SimdOp::Count => {
                        let c = m.iter().filter(|b| **b).count();
                        ret(Value::Fixed(IntTy::Usize, c as i128))
                    }
                    _ => {
                        let first = m.iter().position(|b| *b);
                        let some = first.map(|k| Value::Fixed(IntTy::Usize, k as i128));
                        ret(self.option_val(Ty::Fixed(IntTy::Usize), some))
                    }
                }
            }
            SimdOp::ReduceAdd
            | SimdOp::ReduceMin
            | SimdOp::ReduceMax
            | SimdOp::ReduceAnd
            | SimdOp::ReduceOr
            | SimdOp::ReduceXor => {
                let (lane, xs) = lanes(&vals[0])?;
                let r = match lane {
                    Lane::Int(it) => {
                        let f: &dyn Fn(i128, i128) -> i128 = match op {
                            SimdOp::ReduceAdd => &|x, y| it.wrap(x + y),
                            SimdOp::ReduceMin => &|x: i128, y| x.min(y),
                            SimdOp::ReduceMax => &|x: i128, y| x.max(y),
                            SimdOp::ReduceAnd => &|x, y| x & y,
                            SimdOp::ReduceOr => &|x, y| it.wrap(x | y),
                            _ => &|x, y| it.wrap(x ^ y),
                        };
                        pairwise(&xs, f)
                    }
                    Lane::Float(ft) => {
                        let fop = match op {
                            SimdOp::ReduceAdd => FloatOp::Add,
                            SimdOp::ReduceMin => FloatOp::Min,
                            SimdOp::ReduceMax => FloatOp::Max,
                            _ => return ill(format!("`{name}` of float lanes")),
                        };
                        let f = |x: i128, y: i128| match float::apply(fop, ft, &[bits(x), bits(y)])
                        {
                            float::Out::Float(b) => i128::from(b),
                            _ => unreachable!("a float result"),
                        };
                        pairwise(&xs, &f)
                    }
                };
                ret(scalar(lane, r))
            }
            SimdOp::Reverse => {
                let (lane, xs) = lanes(&vals[0])?;
                ret(Value::Simd(lane, xs.iter().rev().copied().collect()))
            }
            // A 16-lane table serves every 16 lanes; an `n`-lane one, lane `k` its chunk's.
            SimdOp::Lookup16 => {
                let ((lane, xs), (_, table)) = (lanes(&vals[0])?, lanes(&vals[1])?);
                let per_chunk = table.len() == xs.len();
                if table.len() != 16 && !per_chunk {
                    return ill("`simd_lookup16`'s table has neither 16 lanes nor the indices'");
                }
                let base = |k: usize| if per_chunk { k - k % 16 } else { 0 };
                let at = |(k, x): (usize, &i128)| table[base(k) + (x & 15) as usize];
                ret(Value::Simd(lane, xs.iter().enumerate().map(at).collect()))
            }
            // Each pair of lanes' exact products added: wrapping to `i32`, or clamped to `i16`.
            SimdOp::Madd | SimdOp::SaturatingMadd => {
                let ((_, xs), (_, ys)) = (lanes(&vals[0])?, lanes(&vals[1])?);
                let sums = (xs.chunks(2).zip(ys.chunks(2)))
                    .map(|(x, y)| x.iter().zip(y).map(|(a, b)| a * b).sum::<i128>());
                let (wide, out): (_, Rc<[i128]>) = match op {
                    SimdOp::Madd => (IntTy::I32, sums.map(|s| IntTy::I32.wrap(s)).collect()),
                    _ => {
                        let it = IntTy::I16;
                        (
                            it,
                            sums.map(|s| s.clamp(it.min_val(), it.max_val())).collect(),
                        )
                    }
                };
                ret(Value::Simd(Lane::Int(wide), out))
            }
            // The lanes' little-endian bytes, read back `size(U)` at a time.
            SimdOp::Bitcast => {
                let (n, to) = target()?;
                let (lane, xs) = lanes(&vals[0])?;
                let bytes: Vec<u8> = xs.iter().flat_map(|x| lane_le(lane, *x)).collect();
                let w = to.bytes() as usize;
                if bytes.len() != n * w {
                    return ill("`simd_bitcast` changes its operand's size");
                }
                let ys = bytes.chunks(w).map(|c| lane_from_le(to, c));
                ret(Value::Simd(to, ys.collect()))
            }
            // The array's elements, in index order, a byte store's bytes as `u8` lanes; the
            // operand, a `copy` value of scalars, ends here.
            SimdOp::FromArray => {
                let a = vals.pop().expect("an array");
                let Value::Obj(o) = a else {
                    return ill("`simd_from_array` takes an array");
                };
                self.check_obj(o)?;
                if let ObjKind::Array(_, _, Store::Bytes) = self.objs[o].kind {
                    let xs = self.objs[o].bytes.iter().map(|&b| i128::from(b)).collect();
                    self.dropped(None, name, a)?;
                    return ret(Value::Simd(Lane::Int(IntTy::U8), xs));
                }
                let mut lane = None;
                let mut xs = Vec::with_capacity(self.objs[o].fields.len());
                for f in &self.objs[o].fields {
                    let (l, x) = match f {
                        Some(Value::Fixed(it, x)) => (Lane::Int(*it), *x),
                        Some(Value::Float(ft, b)) => (Lane::Float(*ft), i128::from(*b)),
                        _ => return ill("`simd_from_array`'s elements are not lanes"),
                    };
                    lane = Some(l);
                    xs.push(x);
                }
                let Some(lane) = lane else {
                    return ill("`simd_from_array` of an empty array");
                };
                self.dropped(None, name, a)?;
                ret(Value::Simd(lane, xs.into()))
            }
            SimdOp::ToArray => {
                let (lane, xs) = lanes(&vals[0])?;
                let elems = xs.iter().map(|x| scalar(lane, *x)).collect();
                let layout = self.ty_layout(&lane.ty());
                let store = Store::of(&lane.ty());
                ret(self.array_obj(elems, (layout, store))?)
            }
            SimdOp::Load | SimdOp::Store => {
                let (n, lane, stored) = match op {
                    SimdOp::Load => {
                        let (n, lane) = target()?;
                        (n, lane, None)
                    }
                    _ => {
                        let v = vals.pop().expect("a vector to store");
                        let (lane, xs) = lanes(&v)?;
                        (xs.len(), lane, Some(xs))
                    }
                };
                let i = match &vals[1] {
                    Value::Fixed(_, i) => *i,
                    _ => return ill(format!("`{name}`'s index is not a `usize`")),
                };
                let (a, base, len, _) = self.slice_arg(&vals[0])?;
                let fits = usize::try_from(i)
                    .ok()
                    .filter(|i| len >= n && *i <= len - n);
                let Some(i) = fits else {
                    let msg = "vector out of bounds";
                    if caps.is_empty() {
                        return viol(
                            Monitor::Fact,
                            format!("`{name}`: {msg}, which its entry facts ruled out"),
                        );
                    }
                    return self.trigger_panic(&caps, msg, env);
                };
                match stored {
                    None => {
                        let mut out = Vec::with_capacity(n);
                        for k in base + i..base + i + n {
                            self.raw_access(a, k, RawUse::Op(RawOp::PtrRead))?;
                            let acc = self.raw_read_acc(a, k);
                            let v = self.raw_take(a, k, name)?;
                            self.access(self.raw_loc(a, k), acc)?;
                            out.push(lane_of(lane, &v)?);
                        }
                        ret(Value::Simd(lane, out.into()))
                    }
                    Some(xs) => {
                        for (j, k) in (base + i..base + i + n).enumerate() {
                            self.raw_access(a, k, RawUse::Op(RawOp::PtrWrite))?;
                            self.race(Slot::Raw(a, k), Acc::Write)?;
                            self.raw_put(a, k, scalar(lane, xs[j]), name)?;
                            self.race(Slot::Raw(a, k), Acc::Write)?;
                        }
                        ret(Value::Unit)
                    }
                }
            }
        }
    }
}
