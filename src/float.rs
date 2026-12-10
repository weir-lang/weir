//! IEEE 754 semantics of the float built-ins and conversions (systems.md §1.7), over bits: one
//! definition the interpreter and the compile-time evaluator share, which native code matches
//! bit for bit (every operation here is correctly rounded, ties to even, or exact). An `f32`'s
//! bits are the low 32 of a `u64`. A NaN an operation makes is the positive quiet NaN; an
//! operation that only moves the sign (`fneg`, `fabs`) keeps the payload.

use crate::syntax::{FloatOp, FloatTy, IntTy};

/// A float built-in's result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Out {
    Float(u64),
    Bool(bool),
    /// `fto_bits`: the bits, as the unsigned integer of the float's width.
    Bits(u64),
}

/// A value of one float type, so each operation is written once for both widths.
trait F: Copy + PartialOrd {
    const QNAN: Self;
    fn of(bits: u64) -> Self;
    fn bits(self) -> u64;
    fn is_nan(self) -> bool;
    fn zero_neg(self) -> bool;
    fn add(self, o: Self) -> Self;
    fn sub(self, o: Self) -> Self;
    fn mul(self, o: Self) -> Self;
    fn div(self, o: Self) -> Self;
    fn rem(self, o: Self) -> Self;
    fn neg(self) -> Self;
    fn abs(self) -> Self;
    fn sqrt(self) -> Self;
    fn floor(self) -> Self;
    fn ceil(self) -> Self;
    fn trunc(self) -> Self;
    fn round(self) -> Self;
    fn mul_add(self, b: Self, c: Self) -> Self;
}

macro_rules! impl_f {
    ($t:ty, $u:ty, $qnan:expr) => {
        impl F for $t {
            const QNAN: Self = <$t>::from_bits($qnan);
            fn of(bits: u64) -> Self {
                <$t>::from_bits(bits as $u)
            }
            fn bits(self) -> u64 {
                u64::from(self.to_bits())
            }
            fn is_nan(self) -> bool {
                <$t>::is_nan(self)
            }
            fn zero_neg(self) -> bool {
                self == 0.0 && self.is_sign_negative()
            }
            fn add(self, o: Self) -> Self {
                self + o
            }
            fn sub(self, o: Self) -> Self {
                self - o
            }
            fn mul(self, o: Self) -> Self {
                self * o
            }
            fn div(self, o: Self) -> Self {
                self / o
            }
            fn rem(self, o: Self) -> Self {
                self % o
            }
            fn neg(self) -> Self {
                -self
            }
            fn abs(self) -> Self {
                <$t>::abs(self)
            }
            fn sqrt(self) -> Self {
                <$t>::sqrt(self)
            }
            fn floor(self) -> Self {
                <$t>::floor(self)
            }
            fn ceil(self) -> Self {
                <$t>::ceil(self)
            }
            fn trunc(self) -> Self {
                <$t>::trunc(self)
            }
            fn round(self) -> Self {
                <$t>::round(self)
            }
            fn mul_add(self, b: Self, c: Self) -> Self {
                <$t>::mul_add(self, b, c)
            }
        }
    };
}

impl_f!(f32, u32, 0x7fc0_0000);
impl_f!(f64, u64, 0x7ff8_0000_0000_0000);

/// `x`, or the positive quiet NaN where `x` is a NaN.
fn canon<T: F>(x: T) -> T {
    if x.is_nan() { T::QNAN } else { x }
}

/// IEEE 754-2019 `minimumNumber` (`min`) or `maximumNumber`: a NaN operand is ignored, and
/// `-0.0` is below `+0.0`.
fn min_max<T: F>(a: T, b: T, max: bool) -> T {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => T::QNAN,
        (true, false) => b,
        (false, true) => a,
        (false, false) if a == b => match a.zero_neg() != max {
            true => a,
            false => b,
        },
        (false, false) => match (a < b) != max {
            true => a,
            false => b,
        },
    }
}

fn apply_in<T: F>(op: FloatOp, xs: &[u64]) -> Out {
    let x = |i: usize| T::of(xs[i]);
    let f = |v: T| Out::Float(canon(v).bits());
    match op {
        FloatOp::Add => f(x(0).add(x(1))),
        FloatOp::Sub => f(x(0).sub(x(1))),
        FloatOp::Mul => f(x(0).mul(x(1))),
        FloatOp::Div => f(x(0).div(x(1))),
        FloatOp::Rem => f(x(0).rem(x(1))),
        FloatOp::Neg => Out::Float(x(0).neg().bits()),
        FloatOp::Abs => Out::Float(x(0).abs().bits()),
        FloatOp::Sqrt => f(x(0).sqrt()),
        FloatOp::Floor => f(x(0).floor()),
        FloatOp::Ceil => f(x(0).ceil()),
        FloatOp::Trunc => f(x(0).trunc()),
        FloatOp::Round => f(x(0).round()),
        FloatOp::MulAdd => f(x(0).mul_add(x(1), x(2))),
        FloatOp::Min => f(min_max(x(0), x(1), false)),
        FloatOp::Max => f(min_max(x(0), x(1), true)),
        FloatOp::IsNan => Out::Bool(x(0).is_nan()),
        FloatOp::ToBits => Out::Bits(x(0).bits()),
        FloatOp::FromBits => Out::Float(xs[0]),
    }
}

/// Float built-in `op` at type `ft` over operands `xs` (bits; `ffrom_bits`'s operand the
/// integer bits).
pub fn apply(op: FloatOp, ft: FloatTy, xs: &[u64]) -> Out {
    match ft {
        FloatTy::F32 => apply_in::<f32>(op, xs),
        FloatTy::F64 => apply_in::<f64>(op, xs),
    }
}

/// IEEE comparison of `a` and `b` (`Less`, `Equal`, `Greater`), `None` when unordered (a NaN).
pub fn compare(ft: FloatTy, a: u64, b: u64) -> Option<std::cmp::Ordering> {
    match ft {
        FloatTy::F32 => f32::of(a).partial_cmp(&f32::of(b)),
        FloatTy::F64 => f64::of(a).partial_cmp(&f64::of(b)),
    }
}

/// The nearest value of `ft` to integer `v`, ties to even (`nearest`, and `from` where exact).
pub fn from_int(ft: FloatTy, v: i128) -> u64 {
    match ft {
        FloatTy::F32 => u64::from((v as f32).to_bits()),
        FloatTy::F64 => (v as f64).to_bits(),
    }
}

/// `try_from` of integer `v`: its bits when `ft` holds it exactly.
pub fn try_from_int(ft: FloatTy, v: i128) -> Option<u64> {
    let bits = from_int(ft, v);
    (to_int_exact(ft, bits) == Some(v)).then_some(bits)
}

/// The value of `x` when it is an integer (finite, no fraction), as an `i128`; `None` past
/// `i128` too, which no integer type reaches.
fn to_int_exact(ft: FloatTy, x: u64) -> Option<i128> {
    let v = match ft {
        FloatTy::F32 => f64::from(f32::of(x)),
        FloatTy::F64 => f64::of(x),
    };
    let fits = v.is_finite() && v.trunc() == v && v.abs() < 2f64.powi(127);
    fits.then_some(v as i128)
}

/// `try_from` of float `x` to integer type `it`: the integer when `x` is one in `it`'s range.
pub fn try_to_int(ft: FloatTy, x: u64, it: IntTy) -> Option<i128> {
    to_int_exact(ft, x).filter(|v| (it.min_val()..=it.max_val()).contains(v))
}

/// `sat`: `x` truncated toward zero and clamped to `it`'s range, NaN → 0.
pub fn sat_to_int(ft: FloatTy, x: u64, it: IntTy) -> i128 {
    let v = match ft {
        FloatTy::F32 => f64::from(f32::of(x)),
        FloatTy::F64 => f64::of(x),
    };
    // `as` truncates, saturates at `i128`'s bounds and sends NaN to 0.
    (v as i128).clamp(it.min_val(), it.max_val())
}

/// `x` of type `from` as type `to`: exact widening, nearest narrowing (ties to even, past
/// `f32`'s range ±∞), a NaN the positive quiet NaN.
pub fn convert(from: FloatTy, x: u64, to: FloatTy) -> u64 {
    match (from, to) {
        (FloatTy::F32, FloatTy::F64) => canon(f64::from(f32::of(x))).to_bits(),
        (FloatTy::F64, FloatTy::F32) => u64::from(canon(f64::of(x) as f32).to_bits()),
        _ => x,
    }
}

/// How `weir run` prints a float: the shortest digits that read back as `x`, in fixed notation
/// with at least one fraction digit when `x` is zero or `1e-4 <= |x| < 1e16` (`100.0`,
/// `0.0001`), else `d.ddde<X>` (`1e16`, `1.5e-7`); `inf`/`-inf`, and `NaN` without a sign,
/// which is unspecified [Rust's `{:?}` layout]. The native runtime prints the same
/// (`weir_rt_print_float`).
pub fn display(ft: FloatTy, x: u64) -> String {
    let (sci, nan, inf, neg) = match ft {
        FloatTy::F32 => {
            let v = f32::of(x);
            (format!("{v:e}"), v.is_nan(), v.is_infinite(), v < 0.0)
        }
        FloatTy::F64 => {
            let v = f64::of(x);
            (format!("{v:e}"), v.is_nan(), v.is_infinite(), v < 0.0)
        }
    };
    if nan {
        return "NaN".into();
    }
    if inf {
        return if neg { "-inf" } else { "inf" }.into();
    }
    // `{:e}` gives `-d.ddde-X`: the sign, the shortest digits and the exponent.
    let (mantissa, exp) = sci.split_once('e').expect("`{:e}` writes an exponent");
    let exp: i32 = exp.parse().expect("an integer exponent");
    let (sign, mantissa) = match mantissa.strip_prefix('-') {
        Some(m) => ("-", m),
        None => ("", mantissa),
    };
    let digits: String = mantissa.chars().filter(char::is_ascii_digit).collect();
    let zero = digits.bytes().all(|d| d == b'0');
    if zero || (-4..16).contains(&exp) {
        let s = if zero {
            "0.0".to_string()
        } else if exp >= 0 {
            let at = (exp + 1) as usize;
            let int = format!("{digits:0<at$}");
            match &digits[at.min(digits.len())..] {
                "" => format!("{}.0", &int[..at]),
                f => format!("{}.{f}", &int[..at]),
            }
        } else {
            format!("0.{}{digits}", "0".repeat((-exp - 1) as usize))
        };
        format!("{sign}{s}")
    } else {
        let (d, rest) = digits.split_at(1);
        let frac = match rest {
            "" => String::new(),
            r => format!(".{r}"),
        };
        format!("{sign}{d}{frac}e{exp}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn display_is_shortest_digits_in_debug_layout() {
        let d = |v: f64| display(FloatTy::F64, v.to_bits());
        assert_eq!(d(1.5), "1.5");
        assert_eq!(d(0.1 + 0.2), "0.30000000000000004");
        assert_eq!(d(100.0), "100.0");
        assert_eq!(d(123456.5), "123456.5");
        assert_eq!(d(1e15), "1000000000000000.0");
        assert_eq!(d(1e16), "1e16");
        assert_eq!(d(1.5e300), "1.5e300");
        assert_eq!(d(0.0001), "0.0001");
        assert_eq!(d(0.00001), "1e-5");
        assert_eq!(d(-0.0), "-0.0");
        assert_eq!(d(f64::NAN), "NaN");
        assert_eq!(d(f64::NEG_INFINITY), "-inf");
        assert_eq!(display(FloatTy::F32, u64::from(0.1f32.to_bits())), "0.1");
        for v in [
            1.5,
            0.1 + 0.2,
            100.0,
            1e15,
            1e16,
            1.5e300,
            0.00001,
            -0.0,
            123456.5,
        ] {
            assert_eq!(d(v), format!("{v:?}"));
        }
    }

    #[test]
    fn min_max_order_signed_zeros_and_skip_nan() {
        let b = |v: f64| v.to_bits();
        let r = |o: Out| match o {
            Out::Float(x) => f64::from_bits(x),
            _ => unreachable!(),
        };
        let min = |x, y| r(apply(FloatOp::Min, FloatTy::F64, &[b(x), b(y)]));
        let max = |x, y| r(apply(FloatOp::Max, FloatTy::F64, &[b(x), b(y)]));
        assert!(min(0.0, -0.0).is_sign_negative() && min(-0.0, 0.0).is_sign_negative());
        assert!(max(0.0, -0.0).is_sign_positive() && max(-0.0, 0.0).is_sign_positive());
        assert_eq!(min(f64::NAN, 2.0), 2.0);
        assert_eq!(max(1.0, f64::NAN), 1.0);
        assert!(min(f64::NAN, f64::NAN).is_nan());
    }

    #[test]
    fn conversions_round_once_and_saturate() {
        let big = (1i128 << 53) + 1;
        assert_eq!(
            f64::from_bits(from_int(FloatTy::F64, big)),
            9007199254740992.0
        );
        assert_eq!(try_from_int(FloatTy::F64, big), None);
        assert_eq!(
            try_from_int(FloatTy::F64, 1 << 53),
            Some((2f64.powi(53)).to_bits())
        );
        assert_eq!(sat_to_int(FloatTy::F64, f64::NAN.to_bits(), IntTy::I32), 0);
        assert_eq!(sat_to_int(FloatTy::F64, 1e300f64.to_bits(), IntTy::U8), 255);
        assert_eq!(sat_to_int(FloatTy::F64, (-1.9f64).to_bits(), IntTy::I8), -1);
        assert_eq!(
            try_to_int(FloatTy::F64, 3.0f64.to_bits(), IntTy::U8),
            Some(3)
        );
        assert_eq!(try_to_int(FloatTy::F64, 3.5f64.to_bits(), IntTy::U8), None);
        assert_eq!(
            try_to_int(FloatTy::F64, 256.0f64.to_bits(), IntTy::U8),
            None
        );
        let f = convert(FloatTy::F64, 1e300f64.to_bits(), FloatTy::F32);
        assert_eq!(f32::from_bits(f as u32), f32::INFINITY);
    }
}
