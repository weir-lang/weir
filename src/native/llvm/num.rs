//! The numeric operations, one IR sequence per scalar or per lane: integer and float
//! conversions (`from`, `wrap`, `sat`, `nearest`, `try_from`), arithmetic with overflow and
//! saturating arithmetic, the `Bits` built-ins and the float built-ins. A vector operation
//! (`simd.rs`) calls them at its lane count; each takes evaluated values and writes into the
//! body, never reading a MIR operand.

use super::*;

impl<'a> Emitter<'a> {
    /// `vx : src` clamped into `dst`'s range, then resized to it, per lane.
    fn emit_sat_convert(b: &mut Body<'a>, n: u32, src: IntTy, dst: IntTy, vx: Val<'a>) -> Val<'a> {
        let sty = Shaped {
            n,
            t: llvm_int_ty(src),
        };
        let b1 = sty.of("i1");
        let mut cur = vx;
        if may_underflow(src, dst) {
            let min_v = sty.k(dst.min_val());
            let too_low = b.tmp();
            let clamped = b.tmp();
            ir!(b, "  {too_low} = icmp slt {sty} {cur}, {min_v}");
            ir!(
                b,
                "  {clamped} = select {b1} {too_low}, {sty} {min_v}, {sty} {cur}"
            );
            cur = clamped.into();
        }
        if may_overflow(src, dst) {
            let max_v = sty.k(dst.max_val());
            let pred = if src.signed() { "sgt" } else { "ugt" };
            let too_high = b.tmp();
            let clamped = b.tmp();
            ir!(b, "  {too_high} = icmp {pred} {sty} {cur}, {max_v}");
            ir!(
                b,
                "  {clamped} = select {b1} {too_high}, {sty} {max_v}, {sty} {cur}"
            );
            cur = clamped.into();
        }
        emit_resize(b, n, src, dst, cur)
    }

    /// Whether `vx : src` lies in `dst`'s range (an `i1` per lane), and its value resized to
    /// `dst`.
    fn emit_try_from_check(
        b: &mut Body<'a>,
        n: u32,
        src: IntTy,
        dst: IntTy,
        vx: Val<'a>,
    ) -> (Tmp, Val<'a>) {
        let sty = Shaped {
            n,
            t: llvm_int_ty(src),
        };
        let low = may_underflow(src, dst).then(|| {
            let ok_low = b.tmp();
            ir!(
                b,
                "  {ok_low} = icmp sge {sty} {vx}, {}",
                sty.k(dst.min_val())
            );
            ok_low
        });
        let high = may_overflow(src, dst).then(|| {
            let pred = if src.signed() { "sle" } else { "ule" };
            let ok_high = b.tmp();
            ir!(
                b,
                "  {ok_high} = icmp {pred} {sty} {vx}, {}",
                sty.k(dst.max_val())
            );
            ok_high
        });
        let ok_i1 = match (low, high) {
            (None, None) => {
                let r = b.tmp();
                let zero = sty.of("i8").k(0);
                ir!(b, "  {r} = icmp eq {} {zero}, {zero}", sty.of("i8"));
                r
            }
            (Some(one), None) | (None, Some(one)) => one,
            (Some(x), Some(y)) => {
                let r = b.tmp();
                ir!(b, "  {r} = and {} {x}, {y}", sty.of("i1"));
                r
            }
        };
        (ok_i1, emit_resize(b, n, src, dst, vx))
    }

    /// `vx : src` truncated toward zero and clamped to `dst`'s range, a NaN 0, per lane.
    fn emit_float_sat(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        src: FloatTy,
        dst: IntTy,
        vx: Val<'a>,
    ) -> Tmp {
        let int = llvm_int_ty(dst);
        let intr = Intrinsic::FpToIntSat {
            sign: sign_char(dst),
            int,
            ty: src,
            n,
        };
        self.intrinsics.insert(intr);
        let r = b.tmp();
        let ity = Shaped { n, t: int };
        ir!(
            b,
            "  {r} = call {ity} @{intr}({} {vx})",
            ity.of(llvm_float_ty(src))
        );
        r
    }

    /// Whether `vx : src` is exactly a value of `dst`, and the nearest one. Rounding never
    /// takes a value below `src`'s minimum, a power of two, so the conversion is exact when its
    /// result lies below `2^k` past `src`'s maximum and truncates back to `vx`.
    fn emit_try_int_to_float(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        src: IntTy,
        dst: FloatTy,
        vx: Val<'a>,
    ) -> (Tmp, Val<'a>) {
        let fv = emit_int_to_float(b, n, src, dst, vx.clone());
        let below = b.tmp();
        let fty = Shaped {
            n,
            t: llvm_float_ty(dst),
        };
        ir!(
            b,
            "  {below} = fcmp olt {fty} {fv}, {}",
            fty.k(pow2(int_bound(src)))
        );
        let back = self.emit_float_sat(b, n, dst, src, fv.clone());
        let same = b.tmp();
        ir!(
            b,
            "  {same} = icmp eq {} {back}, {vx}",
            fty.of(llvm_int_ty(src))
        );
        let ok = b.tmp();
        ir!(b, "  {ok} = and {} {below}, {same}", fty.of("i1"));
        (ok, fv)
    }

    /// Whether `vx : src` is an integer in `dst`'s range, and that integer: its saturated
    /// truncation converts back to it exactly, and it lies below `2^k` past `dst`'s maximum
    /// (where the saturated value's conversion may round up to it). A NaN compares unequal.
    fn emit_try_float_to_int(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        src: FloatTy,
        dst: IntTy,
        vx: Val<'a>,
    ) -> (Tmp, Val<'a>) {
        let t: Val<'a> = self.emit_float_sat(b, n, src, dst, vx.clone()).into();
        let back = emit_int_to_float(b, n, dst, src, t.clone());
        let fty = Shaped {
            n,
            t: llvm_float_ty(src),
        };
        let same = b.tmp();
        ir!(b, "  {same} = fcmp oeq {fty} {back}, {vx}");
        let below = b.tmp();
        ir!(
            b,
            "  {below} = fcmp olt {fty} {vx}, {}",
            fty.k(pow2(int_bound(dst)))
        );
        let ok = b.tmp();
        ir!(b, "  {ok} = and {} {same}, {below}", fty.of("i1"));
        (ok, t)
    }

    /// `try_from` of `vx` from `src` to `dst`, per lane: whether it is exact (an `i1` per lane)
    /// and the converted value.
    pub(super) fn emit_try(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        src: NumTy,
        dst: NumTy,
        vx: Val<'a>,
    ) -> (Tmp, Val<'a>) {
        match (src, dst) {
            (NumTy::Int(s), NumTy::Int(d)) => Self::emit_try_from_check(b, n, s, d, vx),
            (NumTy::Int(s), NumTy::Float(d)) => self.emit_try_int_to_float(b, n, s, d, vx),
            (NumTy::Float(s), NumTy::Int(d)) => self.emit_try_float_to_int(b, n, s, d, vx),
            (NumTy::Char, NumTy::Int(d)) => Self::emit_try_from_check(b, n, IntTy::U32, d, vx),
            (NumTy::Int(s), NumTy::Char) => {
                let (in_u32, v) = Self::emit_try_from_check(b, n, s, IntTy::U32, vx);
                let sty = Shaped { n, t: "i32" };
                let (x, y, scalar, ok) = (b.tmp(), b.tmp(), b.tmp(), b.tmp());
                // Rust's `char::from_u32`: the surrogates map below 0x800, past 0x10FFFF stays past.
                ir!(b, "  {x} = xor {sty} {v}, {}", sty.k(0xD800));
                ir!(b, "  {y} = sub {sty} {x}, {}", sty.k(0x800));
                ir!(b, "  {scalar} = icmp ult {sty} {y}, {}", sty.k(0x10F800));
                ir!(b, "  {ok} = and {} {in_u32}, {scalar}", sty.of("i1"));
                (ok, v)
            }
            (NumTy::Char, NumTy::Char) => {
                Self::emit_try_from_check(b, n, IntTy::U32, IntTy::U32, vx)
            }
            (NumTy::Float(_), NumTy::Float(_) | NumTy::Char) | (NumTy::Char, NumTy::Float(_)) => {
                unreachable!("`try_from` is not float to float, and no float converts to `char`")
            }
        }
    }

    /// A total conversion of `vx` from `src` to `dst`, per lane.
    pub(super) fn emit_convert(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        kind: ConvertKind,
        src: NumTy,
        dst: NumTy,
        vx: Val<'a>,
    ) -> Val<'a> {
        match (src, dst) {
            (NumTy::Int(s), NumTy::Int(d)) => match kind {
                ConvertKind::From | ConvertKind::Wrap => emit_resize(b, n, s, d, vx),
                ConvertKind::Sat => Self::emit_sat_convert(b, n, s, d, vx),
                ConvertKind::Nearest => unreachable!("`nearest` makes a float"),
            },
            (NumTy::Int(s), NumTy::Float(d)) => emit_int_to_float(b, n, s, d, vx),
            (NumTy::Float(s), NumTy::Float(d)) => emit_float_resize(b, n, s, d, vx),
            (NumTy::Float(s), NumTy::Int(d)) => self.emit_float_sat(b, n, s, d, vx).into(),
            // `from<char, D>` and `from<u8, char>` (R-Char): zero extensions.
            (NumTy::Char, NumTy::Int(d)) => emit_resize(b, n, IntTy::U32, d, vx),
            (NumTy::Int(s), NumTy::Char) => emit_resize(b, n, s, IntTy::U32, vx),
            (NumTy::Char, NumTy::Char) => vx,
            (NumTy::Float(_), NumTy::Char) | (NumTy::Char, NumTy::Float(_)) => {
                unreachable!("no float converts to or from `char`")
            }
        }
    }

    /// `va op vb` at `it` by `llvm.*.with.overflow`, per lane: the wrapped result and whether
    /// it overflowed (an `i1` per lane).
    pub(super) fn emit_overflow(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        op: OverflowOp,
        it: IntTy,
        va: &Val<'a>,
        vb: &Val<'a>,
    ) -> (Tmp, Tmp) {
        let lty = llvm_int_ty(it);
        let t = Shaped { n, t: lty };
        let intr = Intrinsic::Overflow {
            sign: sign_char(it),
            op: overflow_name(op),
            ty: lty,
            n,
        };
        self.intrinsics.insert(intr);
        let pair = b.tmp();
        let val = b.tmp();
        let ovf = b.tmp();
        let pty = format!("{{ {t}, {} }}", t.of("i1"));
        ir!(b, "  {pair} = call {pty} @{intr}({t} {va}, {t} {vb})");
        ir!(b, "  {val} = extractvalue {pty} {pair}, 0");
        ir!(b, "  {ovf} = extractvalue {pty} {pair}, 1");
        (val, ovf)
    }

    /// `saturating_*` of `vx` and `vy` at `it`, per lane.
    pub(super) fn emit_saturating(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        op: SaturatingOp,
        it: IntTy,
        vx: &Val<'a>,
        vy: &Val<'a>,
    ) -> Val<'a> {
        let lty = llvm_int_ty(it);
        let t = Shaped { n, t: lty };
        let sign = sign_char(it);
        let op = match op {
            SaturatingOp::Add => "add",
            SaturatingOp::Sub => "sub",
            SaturatingOp::Mul => {
                let (prod, ovf) = self.emit_overflow(b, n, OverflowOp::Mul, it, vx, vy);
                let b1 = t.of("i1");
                let sat_val = if it.signed() {
                    let x_neg = b.tmp();
                    let y_neg = b.tmp();
                    let res_neg = b.tmp();
                    let lim = b.tmp();
                    let zero = t.k(0);
                    ir!(b, "  {x_neg} = icmp slt {t} {vx}, {zero}");
                    ir!(b, "  {y_neg} = icmp slt {t} {vy}, {zero}");
                    ir!(b, "  {res_neg} = xor {b1} {x_neg}, {y_neg}");
                    ir!(
                        b,
                        "  {lim} = select {b1} {res_neg}, {t} {}, {t} {}",
                        t.k(it.min_val()),
                        t.k(it.max_val())
                    );
                    lim.to_string()
                } else {
                    t.k(it.max_val())
                };
                let res = b.tmp();
                ir!(b, "  {res} = select {b1} {ovf}, {t} {sat_val}, {t} {prod}");
                return res.into();
            }
        };
        let intr = Intrinsic::Sat {
            sign,
            op,
            ty: lty,
            n,
        };
        self.intrinsics.insert(intr);
        let res = b.tmp();
        ir!(b, "  {res} = call {t} @{intr}({t} {vx}, {t} {vy})");
        res.into()
    }

    /// `count_ones` and the other `Bits` built-ins at `it`, per lane, over `vs` (`BitsOp::apply`).
    pub(super) fn emit_bits(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        op: BitsOp,
        it: IntTy,
        vs: &[Val<'a>],
    ) -> Val<'a> {
        let ty = llvm_int_ty(it);
        let t = Shaped { n, t: ty };
        let x = &vs[0];
        let (name, args) = match op {
            BitsOp::CountOnes => ("ctpop", format!("{t} {x}")),
            BitsOp::LeadingZeros => ("ctlz", format!("{t} {x}, i1 false")),
            BitsOp::TrailingZeros => ("cttz", format!("{t} {x}, i1 false")),
            // One byte has no byte to swap with, and `llvm.bswap` takes 16 bits and up.
            BitsOp::SwapBytes if it.bits() == 8 => return x.clone(),
            BitsOp::SwapBytes => ("bswap", format!("{t} {x}")),
            // A funnel shift of a value with itself is a rotation, by the amount modulo the
            // width.
            BitsOp::RotateLeft => ("fshl", format!("{t} {x}, {t} {x}, {t} {}", vs[1])),
            BitsOp::RotateRight => ("fshr", format!("{t} {x}, {t} {x}, {t} {}", vs[1])),
            // The exact product at twice the width, its high half shifted down: x86-64 and
            // AArch64 select one widening multiply (`mul`, `umulh`/`smulh`).
            BitsOp::MulHigh => {
                let wide = t.of(match it.bits() {
                    8 => "i16",
                    16 => "i32",
                    32 => "i64",
                    _ => "i128",
                });
                let ext = if it.signed() { "sext" } else { "zext" };
                let (a, c, p, h, r) = (b.tmp(), b.tmp(), b.tmp(), b.tmp(), b.tmp());
                ir!(b, "  {a} = {ext} {t} {x} to {wide}");
                ir!(b, "  {c} = {ext} {t} {} to {wide}", vs[1]);
                ir!(b, "  {p} = mul {wide} {a}, {c}");
                ir!(b, "  {h} = lshr {wide} {p}, {}", wide.k(it.bits()));
                ir!(b, "  {r} = trunc {wide} {h} to {t}");
                return r.into();
            }
            // `@llvm.clmul` (LLVM 23): `pclmulqdq`/`pmull` where the target has one.
            BitsOp::CarrylessMul => ("clmul", format!("{t} {x}, {t} {}", vs[1])),
        };
        let intr = Intrinsic::Bits { name, ty, n };
        self.intrinsics.insert(intr);
        let r = b.tmp();
        ir!(b, "  {r} = call {t} @{intr}({args})");
        r.into()
    }

    /// Float built-in `op` at `ft` over operands `vs` (systems.md §1.7), per lane: its result
    /// and the result's IR type (`fis_nan`'s an `i1` per lane).
    pub(super) fn emit_float_op(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        op: FloatOp,
        ft: FloatTy,
        vs: &[Val<'a>],
    ) -> (Tmp, Shaped) {
        let fty = Shaped {
            n,
            t: llvm_float_ty(ft),
        };
        let bits = fty.of(llvm_int_ty(ft.bits_ty()));
        let r = b.tmp();
        let inst = |b: &mut Body<'a>, inst: &str| {
            ir!(b, "  {r} = {inst} {fty} {}, {}", vs[0], vs[1]);
            (r, fty)
        };
        let name = match op {
            FloatOp::Add => return inst(b, "fadd"),
            FloatOp::Sub => return inst(b, "fsub"),
            FloatOp::Mul => return inst(b, "fmul"),
            FloatOp::Div => return inst(b, "fdiv"),
            FloatOp::Rem => return inst(b, "frem"),
            FloatOp::Neg => {
                ir!(b, "  {r} = fneg {fty} {}", vs[0]);
                return (r, fty);
            }
            FloatOp::IsNan => {
                ir!(b, "  {r} = fcmp uno {fty} {}, {}", vs[0], vs[0]);
                return (r, fty.of("i1"));
            }
            FloatOp::ToBits => {
                ir!(b, "  {r} = bitcast {fty} {} to {bits}", vs[0]);
                return (r, bits);
            }
            FloatOp::FromBits => {
                ir!(b, "  {r} = bitcast {bits} {} to {fty}", vs[0]);
                return (r, fty);
            }
            FloatOp::Abs => "fabs",
            FloatOp::Sqrt => "sqrt",
            FloatOp::Floor => "floor",
            FloatOp::Ceil => "ceil",
            FloatOp::Trunc => "trunc",
            // Ties away from zero.
            FloatOp::Round => "round",
            FloatOp::MulAdd => "fma",
            // IEEE 754-2019 `minimumNumber`/`maximumNumber`: `-0.0 < +0.0`, a NaN ignored.
            FloatOp::Min => "minimumnum",
            FloatOp::Max => "maximumnum",
        };
        let intr = Intrinsic::Float {
            name,
            ty: ft,
            arity: vs.len() as u8,
            n,
        };
        self.intrinsics.insert(intr);
        let mut args = String::new();
        for v in vs {
            arg_sep(&mut args);
            let _ = write!(args, "{fty} {v}");
        }
        ir!(b, "  {r} = call {fty} @{intr}({args})");
        (r, fty)
    }
}

/// `2^k` as a float constant of either type (`k` at most 64).
fn pow2(k: u32) -> Val<'static> {
    Val::Float((1023 + u64::from(k)) << 52)
}

/// `k` such that `2^k` is the least power of two above `it`'s maximum.
fn int_bound(it: IntTy) -> u32 {
    it.bits() - u32::from(it.signed())
}

fn sign_char(it: IntTy) -> char {
    if it.signed() { 's' } else { 'u' }
}

/// Whether a value of `src` may lie below `dst`'s minimum.
fn may_underflow(src: IntTy, dst: IntTy) -> bool {
    src.signed() && (!dst.signed() || src.bits() > dst.bits())
}

/// Whether a value of `src` may lie above `dst`'s maximum.
fn may_overflow(src: IntTy, dst: IntTy) -> bool {
    src.bits() > dst.bits() || (src.bits() == dst.bits() && !src.signed() && dst.signed())
}

/// `v : src` sign- or zero-extended, or truncated, to `dst`, in each of `n` lanes (a scalar
/// when `n` is 0).
fn emit_resize<'a>(b: &mut Body<'_>, n: u32, src: IntTy, dst: IntTy, v: Val<'a>) -> Val<'a> {
    if src.bits() == dst.bits() {
        return v;
    }
    let sty = Shaped {
        n,
        t: llvm_int_ty(src),
    };
    let dty = sty.of(llvm_int_ty(dst));
    let r = b.tmp();
    if src.bits() < dst.bits() {
        let cast = if src.signed() { "sext" } else { "zext" };
        ir!(b, "  {r} = {cast} {sty} {v} to {dty}");
    } else {
        ir!(b, "  {r} = trunc {sty} {v} to {dty}");
    }
    r.into()
}

/// `v : src` as the nearest `dst`, ties to even (`sitofp`/`uitofp` round once), per lane.
fn emit_int_to_float<'a>(
    b: &mut Body<'_>,
    n: u32,
    src: IntTy,
    dst: FloatTy,
    v: Val<'a>,
) -> Val<'a> {
    let cast = if src.signed() { "sitofp" } else { "uitofp" };
    let r = b.tmp();
    let sty = Shaped {
        n,
        t: llvm_int_ty(src),
    };
    let dty = sty.of(llvm_float_ty(dst));
    ir!(b, "  {r} = {cast} {sty} {v} to {dty}");
    r.into()
}

/// `v : src` widened exactly or narrowed to the nearest `dst`, per lane.
fn emit_float_resize<'a>(
    b: &mut Body<'_>,
    n: u32,
    src: FloatTy,
    dst: FloatTy,
    v: Val<'a>,
) -> Val<'a> {
    if src == dst {
        return v;
    }
    let cast = if src.bits() < dst.bits() {
        "fpext"
    } else {
        "fptrunc"
    };
    let r = b.tmp();
    let sty = Shaped {
        n,
        t: llvm_float_ty(src),
    };
    let dty = sty.of(llvm_float_ty(dst));
    ir!(b, "  {r} = {cast} {sty} {v} to {dty}");
    r.into()
}
