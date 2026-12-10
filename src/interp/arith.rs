//! Integer arithmetic: operator and built-in evaluation at one integer type, overflow checks,
//! conversions, and unsuffixed literals.

use super::*;
use crate::float;

/// Two integer operands at one type: an `Int` beside a fixed-width value takes its type, two
/// `Int`s are `i64`. The flag says both were `Int`, so the result is one too (`num`).
fn int_pair(a: &Value<'_>, b: &Value<'_>) -> Option<(IntTy, i128, i128, bool)> {
    match (a, b) {
        (&Value::Fixed(ta, x), &Value::Fixed(tb, y)) if ta == tb => Some((ta, x, y, false)),
        (&Value::Fixed(it, x), &Value::Int(y)) => Some((it, x, it.wrap(i128::from(y)), false)),
        (&Value::Int(x), &Value::Fixed(it, y)) => Some((it, it.wrap(i128::from(x)), y, false)),
        (&Value::Int(x), &Value::Int(y)) => Some((IntTy::I64, i128::from(x), i128::from(y), true)),
        _ => None,
    }
}

/// The two operands of a fixed-width arithmetic built-in, as `int_pair` pairs them.
fn fixed_pair(mut vals: Vals<'_>) -> R<(IntTy, i128, i128, bool)> {
    let b = vals.pop().expect("b");
    let a = vals.pop().expect("a");
    int_pair(&a, &b).map_or_else(|| ill("fixed-width arithmetic operands do not match"), Ok)
}

/// The value and amount of a shift built-in: the value's type decides; an amount of another
/// fixed width (an unsigned one, W-Type) keeps its value, an `Int` one is read at the value's
/// type as `int_pair` reads it (decision 9422).
fn shift_pair(mut vals: Vals<'_>) -> R<(IntTy, i128, i128, bool)> {
    let k = vals.pop().expect("amount");
    let a = vals.pop().expect("value");
    match (a, k) {
        (Value::Fixed(it, x), Value::Fixed(_, y)) => Ok((it, x, y, false)),
        (Value::Int(x), Value::Fixed(_, y)) => Ok((IntTy::I64, i128::from(x), y, true)),
        (a, k) => int_pair(&a, &k).map_or_else(|| ill("shift operands do not match"), Ok),
    }
}

/// `fixed_pair`, or `shift_pair` for a shift.
fn arith_pair(op: ArithOp, vals: Vals<'_>) -> R<(IntTy, i128, i128, bool)> {
    match op {
        ArithOp::Shl | ArithOp::Shr => shift_pair(vals),
        _ => fixed_pair(vals),
    }
}

/// Result `r` at type `it`, an `Int` when both operands were.
pub(super) fn num<'p>(it: IntTy, r: i128, int: bool) -> Value<'p> {
    if int {
        Value::Int(r as i64)
    } else {
        Value::Fixed(it, r)
    }
}

/// `add[p](a, b)`, `sub`, `mul`, `div` or `rem` on two integers `vals` of one type, as
/// `panic_arith_op` computes it: its value, or the message its `Panic` panics with. `None` for
/// any other built-in or operands, which `builtin_done` takes.
pub(super) fn scalar_arith<'p>(
    name: Builtin,
    vals: &[Value<'p>],
) -> Option<Result<Value<'p>, &'static str>> {
    let op = match name {
        Builtin::Add => ArithOp::Add,
        Builtin::Sub => ArithOp::Sub,
        Builtin::Mul => ArithOp::Mul,
        Builtin::Div => ArithOp::Div,
        Builtin::Rem => ArithOp::Rem,
        _ => return None,
    };
    let [a, b] = vals else { return None };
    Some(match (a, b) {
        (&Value::Int(x), &Value::Int(y)) => int_eval(op, x, y).map(Value::Int),
        _ => {
            let (it, x, y, int) = int_pair(a, b)?;
            checked_eval(op, it, x, y).map(|r| num(it, r, int))
        }
    })
}

/// `checked_eval` at `Int`'s type, `i64`, whose bounds are the machine's.
fn int_eval(op: ArithOp, x: i64, y: i64) -> Result<i64, &'static str> {
    let r = match op {
        ArithOp::Div | ArithOp::Rem if y == 0 => return Err("division by zero"),
        ArithOp::Add => x.checked_add(y),
        ArithOp::Sub => x.checked_sub(y),
        ArithOp::Mul => x.checked_mul(y),
        ArithOp::Div => x.checked_div(y),
        ArithOp::Rem => x.checked_rem(y),
        ArithOp::Shl | ArithOp::Shr => {
            return checked_eval(op, IntTy::I64, x.into(), y.into()).map(|r| r as i64);
        }
    };
    r.ok_or("integer overflow")
}

/// `bit_and`, `bit_or`, `bit_xor`: a bitwise operator on the two's-complement values of one
/// integer type. It never overflows (decision 446).
pub(super) fn bit_op<'p>(vals: Vals<'p>, op: fn(i128, i128) -> i128) -> R<Mode<'p>> {
    let (it, x, y, int) = fixed_pair(vals)?;
    Ok(Mode::Ret(num(it, it.wrap(op(x, y)), int)))
}

/// `bit_not`.
pub(super) fn bit_not<'p>(mut vals: Vals<'p>) -> R<Mode<'p>> {
    match vals.pop().expect("a") {
        Value::Int(x) => Ok(Mode::Ret(Value::Int(!x))),
        Value::Fixed(it, x) => Ok(Mode::Ret(Value::Fixed(it, it.wrap(!x)))),
        _ => ill("bitwise operand is not an integer"),
    }
}

/// `count_ones` and the other `Bits` built-ins on a fixed-width operand (and amount).
pub(super) fn bits_op<'p>(op: BitsOp, mut vals: Vals<'p>) -> R<Mode<'p>> {
    let (it, x, n) = if Builtin::Bits(op).spec().arity == 2 {
        let (it, x, n, _) = fixed_pair(vals)?;
        (it, x, n)
    } else {
        match vals.pop().expect("a") {
            Value::Fixed(it, x) => (it, x, 0),
            _ => return ill(format!("`{}` takes a fixed-width integer", op.name())),
        }
    };
    Ok(Mode::Ret(Value::Fixed(it, op.apply(it, x, n))))
}

/// `saturating_add` and kin: the result `op` computes, clamped to the operands' type (`Int`'s
/// is `i64`'s). `op` saturates at `i128`'s bounds: a sum of two 64-bit values always fits an
/// `i128`, but a product of two near `u64::MAX` does not (decision 557).
pub(super) fn saturating_op<'p>(vals: Vals<'p>, op: fn(i128, i128) -> i128) -> R<Mode<'p>> {
    let (it, x, y, int) = fixed_pair(vals)?;
    let clamped = op(x, y).clamp(it.min_val(), it.max_val());
    Ok(Mode::Ret(num(it, clamped, int)))
}

pub(super) fn checked_eval(op: ArithOp, it: IntTy, x: i128, y: i128) -> Result<i128, &'static str> {
    let r = match op {
        ArithOp::Add => x + y,
        ArithOp::Sub => x - y,
        // An `i128` overflow is past every 64-bit type's range, an overflow too.
        ArithOp::Mul => x.checked_mul(y).ok_or("integer overflow")?,
        // A shift takes an amount in `0..bits` (else it traps, as `add[p]` does). Bits it moves
        // out of the value are no overflow: the result keeps the low bits (decision 446).
        ArithOp::Shl | ArithOp::Shr => {
            if !(0..i128::from(it.bits())).contains(&y) {
                return Err("shift amount out of range");
            }
            return Ok(if op == ArithOp::Shl {
                it.wrap(x << y)
            } else {
                x >> y
            });
        }
        ArithOp::Div | ArithOp::Rem => {
            if y == 0 {
                return Err("division by zero");
            }
            if it.signed() && x == it.min_val() && y == -1 {
                return Err("integer overflow");
            }
            if op == ArithOp::Div { x / y } else { x % y }
        }
    };
    if !(it.min_val()..=it.max_val()).contains(&r) {
        Err("integer overflow")
    } else {
        Ok(r)
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// An unsuffixed literal `e` = `n`: at the fixed width the checker gave it (R-IntLit,
    /// decision 392), else an `Int`.
    #[inline]
    pub(super) fn unsuffixed(&self, e: &Expr, n: u64) -> Value<'p> {
        match (self.prep.width(self.idx, e), i64::try_from(n)) {
            (Some(it), _) => Value::Fixed(it, it.wrap(n as i128)),
            (None, Ok(v)) => Value::Int(v),
            (None, Err(_)) => Value::Fixed(IntTy::U64, n as i128),
        }
    }

    /// Float literal `e` with digits `s` and suffix `t`: rounded to its suffix's type, else to
    /// the type the checker gave it (`f64` unchecked).
    pub(super) fn float_lit(&self, e: &Expr, s: &str, t: Option<FloatTy>) -> R<Value<'p>> {
        let ft = t.unwrap_or_else(|| self.idx.float_literal(e));
        match ft.lit_bits(s) {
            Some(b) => Ok(Value::Float(ft, b)),
            None => ill(format!("float literal `{s}` rounds to infinity in `{ft}`")),
        }
    }

    pub(super) fn coerce_fixed(it: IntTy, v: Value<'p>) -> Value<'p> {
        match v {
            Value::Int(x) => Value::Fixed(it, it.wrap(x as i128)),
            Value::Fixed(_, x) => Value::Fixed(it, it.wrap(x)),
            other => other,
        }
    }

    /// `add_proved(a, b)` and kin: the arithmetic of `add[p]`, where an overflow or a zero
    /// divisor means the facts the checker relied on were false (R-OverflowFact).
    pub(super) fn proved_arith_op(&mut self, name: Builtin, vals: Vals<'p>) -> R<Mode<'p>> {
        let op = name.arith().expect("a proved arithmetic built-in");
        let (it, x, y, int) = arith_pair(op, vals)?;
        match checked_eval(op, it, x, y) {
            Ok(r) => Ok(Mode::Ret(num(it, r, int))),
            Err(msg) => viol(
                Monitor::Fact,
                format!("`{name}`: {msg} the facts ruled out"),
            ),
        }
    }

    pub(super) fn eval_bin(&mut self, op: BinOp, lhs: Value<'p>, rhs: Value<'p>) -> R<Value<'p>> {
        // `Int`s, the common case: as `int_pair` reads them, at `i64`.
        if let (&Value::Int(x), &Value::Int(y)) = (&lhs, &rhs) {
            return Ok(match op {
                BinOp::WrapAdd => Value::Int(x.wrapping_add(y)),
                BinOp::WrapSub => Value::Int(x.wrapping_sub(y)),
                BinOp::WrapMul => Value::Int(x.wrapping_mul(y)),
                BinOp::Lt => Value::Bool(x < y),
                BinOp::Gt => Value::Bool(x > y),
                BinOp::Le => Value::Bool(x <= y),
                BinOp::Ge => Value::Bool(x >= y),
                BinOp::Eq => Value::Bool(x == y),
            });
        }
        if let (Value::Float(ft, a), Value::Float(fb, b)) = (&lhs, &rhs) {
            use std::cmp::Ordering::*;
            if ft != fb {
                return ill("comparison operands do not match");
            }
            // IEEE: a NaN is unordered, so every comparison with one is false.
            let c = float::compare(*ft, *a, *b);
            return Ok(Value::Bool(match op {
                BinOp::Lt => c == Some(Less),
                BinOp::Gt => c == Some(Greater),
                BinOp::Le => matches!(c, Some(Less | Equal)),
                BinOp::Ge => matches!(c, Some(Greater | Equal)),
                BinOp::Eq => c == Some(Equal),
                BinOp::WrapAdd | BinOp::WrapSub | BinOp::WrapMul => {
                    return ill("wrapping arithmetic on floats");
                }
            }));
        }
        if let (Value::Char(a), Value::Char(b)) = (&lhs, &rhs) {
            return Ok(Value::Bool(match op {
                BinOp::Lt => a < b,
                BinOp::Gt => a > b,
                BinOp::Le => a <= b,
                BinOp::Ge => a >= b,
                BinOp::Eq => a == b,
                BinOp::WrapAdd | BinOp::WrapSub | BinOp::WrapMul => {
                    return ill("wrapping arithmetic on `char`");
                }
            }));
        }
        let Some((it, x, y, int)) = int_pair(&lhs, &rhs) else {
            return ill("arithmetic or comparison operands do not match");
        };
        Ok(match op {
            BinOp::WrapAdd => num(it, it.wrap(x + y), int),
            BinOp::WrapSub => num(it, it.wrap(x - y), int),
            // The product wraps at 128 bits, which keeps its low 64 (`x * y` can pass `i128`).
            BinOp::WrapMul => num(it, it.wrap(x.wrapping_mul(y)), int),
            BinOp::Lt => Value::Bool(x < y),
            BinOp::Gt => Value::Bool(x > y),
            BinOp::Le => Value::Bool(x <= y),
            BinOp::Ge => Value::Bool(x >= y),
            BinOp::Eq => Value::Bool(x == y),
        })
    }

    pub(super) fn panic_arith_op(
        &mut self,
        name: Builtin,
        caps: &[Id],
        vals: Vals<'p>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let op = name.arith().expect("an arithmetic built-in");
        let (it, x, y, int) = arith_pair(op, vals)?;
        match checked_eval(op, it, x, y) {
            Ok(r) => Ok(Mode::Ret(num(it, r, int))),
            Err(msg) => self.trigger_panic(caps, msg, env),
        }
    }

    pub(super) fn checked_arith_op(&mut self, name: Builtin, vals: Vals<'p>) -> R<Mode<'p>> {
        let op = name.arith().expect("a checked arithmetic built-in");
        let (it, x, y, int) = fixed_pair(vals)?;
        let out = checked_eval(op, it, x, y).ok().map(|r| num(it, r, int));
        let ty = if int { Ty::Int } else { Ty::Fixed(it) };
        Ok(Mode::Ret(self.option_val(ty, out)))
    }

    pub(super) fn convert_op(
        &mut self,
        op: ConvertOp,
        targs: &'p [(Ty, Span)],
        mut vals: Vec<Value<'p>>,
        env: &Env<'_>,
    ) -> R<Mode<'p>> {
        let name = op.name();
        let [(src_ty, _), (dst_ty, _)] = targs else {
            return ill(format!("`{name}` takes 2 type arguments"));
        };
        // `Int` is the 64-bit signed type (`Value::Int`); its range is `i64`'s. A `Simd`
        // converts lane by lane (systems.md §18.2).
        let endpoint = |t: &Ty| match *t {
            Ty::Int => Some((End::Int(IntTy::I64, true), false)),
            Ty::Fixed(it) => Some((End::Int(it, false), false)),
            Ty::Float(ft) => Some((End::Float(ft), false)),
            Ty::Char => Some((End::Char, false)),
            Ty::Simd(_, Lane::Int(it)) => Some((End::Int(it, false), true)),
            Ty::Simd(_, Lane::Float(ft)) => Some((End::Float(ft), true)),
            _ => None,
        };
        let dst_ty = subst_ty_env(dst_ty, env);
        let (Some((src, _)), Some((dst, vector))) =
            (endpoint(&subst_ty_env(src_ty, env)), endpoint(&dst_ty))
        else {
            return ill(format!(
                "`{name}` type arguments must be integer, float or `char` types"
            ));
        };
        let x = vals.pop();
        if vector {
            let Some(Value::Simd(_, xs)) = x else {
                return ill(format!("`{name}` operand is not of its source type"));
            };
            let lane = match dst {
                End::Int(it, _) => Lane::Int(it),
                End::Float(ft) => Lane::Float(ft),
                End::Char => return ill(format!("`{name}` makes no vector of `char`")),
            };
            let mut out = Vec::with_capacity(xs.len());
            for &x in xs.iter() {
                let x = match src {
                    End::Int(..) => X::Int(x),
                    End::Float(ft) => X::Float(ft, x as u64),
                    End::Char => return ill(format!("`{name}` takes no vector of `char`")),
                };
                match convert_lane(op, x, dst)? {
                    Some(Value::Fixed(_, n)) => out.push(n),
                    Some(Value::Float(_, b)) => out.push(i128::from(b)),
                    Some(_) => return ill(format!("`{name}` gave a lane of no lane type")),
                    None => return Ok(Mode::Ret(self.option_val(dst_ty.into_owned(), None))),
                }
            }
            let v = Value::Simd(lane, out.into());
            return Ok(Mode::Ret(match op {
                ConvertOp::TryFrom => self.option_val(dst_ty.into_owned(), Some(v)),
                _ => v,
            }));
        }
        let x = match (x, src) {
            (Some(Value::Fixed(_, n)), End::Int(..)) => X::Int(n),
            (Some(Value::Int(n)), End::Int(it, _)) => X::Int(it.wrap(n as i128)),
            (Some(Value::Float(ft, b)), End::Float(_)) => X::Float(ft, b),
            (Some(Value::Char(c)), End::Char) => X::Char(c),
            _ => return ill(format!("`{name}` operand is not of its source type")),
        };
        let res = convert_lane(op, x, dst)?;
        Ok(Mode::Ret(match op {
            ConvertOp::TryFrom => self.option_val(dst_ty.into_owned(), res),
            _ => res.expect("only `try_from` fails"),
        }))
    }

    /// A float built-in (systems.md §1.7), by `float::apply`; `ffrom_bits`'s type argument
    /// names its float type.
    pub(super) fn float_op(
        &mut self,
        op: FloatOp,
        targs: &'p [(Ty, Span)],
        vals: Vec<Value<'p>>,
        env: &Env<'_>,
    ) -> R<Mode<'p>> {
        let name = op.name();
        let (ft, xs) = if op == FloatOp::FromBits {
            let ft = match targs.first().map(|(t, _)| subst_ty_env(t, env)).as_deref() {
                Some(&Ty::Float(ft)) => ft,
                _ => return ill(format!("`{name}` takes a float type argument")),
            };
            match vals.as_slice() {
                [Value::Fixed(it, n)] if *it == ft.bits_ty() => (ft, vec![*n as u64]),
                _ => return ill(format!("`{name}` operand is not `{}`", ft.bits_ty())),
            }
        } else {
            let mut ft = None;
            let mut xs = Vec::with_capacity(vals.len());
            for v in &vals {
                match v {
                    Value::Float(t, b) if ft.is_none_or(|f| f == *t) => {
                        ft = Some(*t);
                        xs.push(*b);
                    }
                    _ => return ill(format!("`{name}` operands are not floats of one type")),
                }
            }
            (ft.expect("a float operand"), xs)
        };
        Ok(Mode::Ret(match float::apply(op, ft, &xs) {
            float::Out::Float(b) => Value::Float(ft, b),
            float::Out::Bool(b) => Value::Bool(b),
            float::Out::Bits(b) => Value::Fixed(ft.bits_ty(), i128::from(b)),
        }))
    }
}

/// A conversion's endpoint: an integer type (`true` for `Int`) or a float type.
#[derive(Clone, Copy)]
enum End {
    Int(IntTy, bool),
    Float(FloatTy),
    Char,
}

/// A converted operand: an integer's value or a float's bits.
#[derive(Clone, Copy)]
enum X {
    Int(i128),
    Float(FloatTy, u64),
    Char(char),
}

/// `op` of one scalar `x` to `dst`; `None` only where `try_from` fails.
fn convert_lane<'p>(op: ConvertOp, x: X, dst: End) -> R<Option<Value<'p>>> {
    let int = |it: IntTy, int: bool, n: i128| match int {
        true => Value::Int(n as i64),
        false => Value::Fixed(it, n),
    };
    Ok(match (op, x, dst) {
        (ConvertOp::From | ConvertOp::Wrap | ConvertOp::Sat, X::Int(x), End::Int(it, i)) => {
            Some(int(
                it,
                i,
                match op {
                    ConvertOp::Wrap => it.wrap(x),
                    ConvertOp::Sat => x.clamp(it.min_val(), it.max_val()),
                    _ => x,
                },
            ))
        }
        (ConvertOp::TryFrom, X::Int(x), End::Int(it, i)) => (it.min_val()..=it.max_val())
            .contains(&x)
            .then(|| int(it, i, x)),
        (ConvertOp::From | ConvertOp::Nearest, X::Int(x), End::Float(ft)) => {
            Some(Value::Float(ft, float::from_int(ft, x)))
        }
        (ConvertOp::TryFrom, X::Int(x), End::Float(ft)) => {
            float::try_from_int(ft, x).map(|b| Value::Float(ft, b))
        }
        (ConvertOp::From | ConvertOp::Nearest, X::Float(s, b), End::Float(ft)) => {
            Some(Value::Float(ft, float::convert(s, b, ft)))
        }
        (ConvertOp::Sat, X::Float(s, b), End::Int(it, i)) => {
            Some(int(it, i, float::sat_to_int(s, b, it)))
        }
        // A `char` converts by `from` and `try_from` alone, to or from an integer (R-Char).
        (ConvertOp::From | ConvertOp::TryFrom, X::Char(c), End::Int(it, i)) => {
            let n = i128::from(u32::from(c));
            (op == ConvertOp::From || (it.min_val()..=it.max_val()).contains(&n))
                .then(|| int(it, i, n))
        }
        (ConvertOp::From | ConvertOp::TryFrom, X::Int(x), End::Char) => {
            match (u32::try_from(x).ok().and_then(char::from_u32), op) {
                (Some(c), _) => Some(Value::Char(c)),
                (None, ConvertOp::TryFrom) => None,
                (None, _) => return ill(format!("`from` of {x} makes no `char`")),
            }
        }
        (ConvertOp::From | ConvertOp::TryFrom, X::Char(c), End::Char) => Some(Value::Char(c)),
        (ConvertOp::TryFrom, X::Float(s, b), End::Int(it, i)) => {
            float::try_to_int(s, b, it).map(|n| int(it, i, n))
        }
        _ => {
            return ill(format!(
                "`{}` does not convert between these types",
                op.name()
            ));
        }
    })
}
