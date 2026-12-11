//! The vector forms of `Rvalue::Simd` (systems.md §18.2): masks, lane-wise operations over
//! the numeric ones of `num.rs`, reductions, `simd_lookup16` and `simd_madd` with the
//! instruction the target's `Isa` offers, and the shuffles joining their parts.

use super::*;

impl<'a> Emitter<'a> {
    /// Mask operand `op` of `n` lanes of `lane`, loaded and narrowed to `<n x i1>`.
    fn emit_mask(&mut self, b: &mut Body<'a>, op: &'a Operand, n: u32, lane: Lane) -> Tmp {
        let v = self.emit_operand(b, op);
        let r = b.tmp();
        let mem = Shaped {
            n,
            t: llvm_mask_lane(lane),
        };
        ir!(b, "  {r} = trunc {mem} {v} to {}", mem.of("i1"));
        r
    }

    /// `llvm.vector.reduce.<op>` of `v`, `n` lanes of integer type `ty`.
    fn emit_reduce(
        &mut self,
        b: &mut Body<'a>,
        op: &'static str,
        n: u32,
        ty: &'static str,
        v: impl Display,
    ) -> Tmp {
        let intr = Intrinsic::Reduce { op, ty, n };
        self.intrinsics.insert(intr);
        let r = b.tmp();
        ir!(b, "  {r} = call {ty} @{intr}({} {v})", Shaped { n, t: ty });
        r
    }

    /// `mask_bits` of `<n x i1>` mask `m`: lane `k` at bit `k` of an `i64`.
    fn emit_mask_bits(b: &mut Body<'a>, n: u32, m: Tmp) -> Tmp {
        let bits = b.tmp();
        ir!(b, "  {bits} = bitcast <{n} x i1> {m} to i{n}");
        if n == 64 {
            return bits;
        }
        let wide = b.tmp();
        ir!(b, "  {wide} = zext i{n} {bits} to i64");
        wide
    }

    /// Vector operation `op` over `args`, whose first vector has `n` lanes of `lane`, into
    /// `dst` of type `dst_ty` (systems.md §18.2): each lane-wise one is the scalar instruction
    /// at the vector type; a `Mask` result is stored with its lanes sign-extended.
    pub(super) fn emit_simd(
        &mut self,
        b: &mut Body<'a>,
        op: SimdRv,
        (n, lane): (u32, Lane),
        args: &'a [Operand],
        dst_ty: &MirTy,
        dst: &Addr<'a>,
    ) {
        let et = llvm_lane_ty(lane);
        let vt = Shaped { n, t: et };
        let m1 = vt.of("i1");
        let r: Val<'a> = match op {
            SimdRv::Select => {
                let m = self.emit_mask(b, &args[0], n, lane);
                let x = self.emit_operand(b, &args[1]);
                let y = self.emit_operand(b, &args[2]);
                let r = b.tmp();
                ir!(b, "  {r} = select {m1} {m}, {vt} {x}, {vt} {y}");
                r.into()
            }
            // A stored mask's lanes are all ones or all zeros, so every lane is set iff no bit
            // of its complement is: one integer compare of the complement's bits with zero,
            // which x86 selects as one `ptest` with SSE4.1, of a compare's operands, even where
            // a `mask_bits` of the same mask needs its `pmovmskb` (the `i1` reduction is that
            // `pmovmskb` compared with -1 then, and is the shorter form without `ptest`; the
            // mask's own bits compared with -1 keep an `and` of its operands live; decision
            // 7516).
            SimdRv::MaskQuery(SimdOp::All) if self.fn_isa.sse41 => {
                let w = self.emit_operand(b, &args[0]);
                let mem = Shaped {
                    n,
                    t: llvm_mask_lane(lane),
                };
                let bits = n * lane.bytes() as u32 * 8;
                let (clear, whole, all, r) = (b.tmp(), b.tmp(), b.tmp(), b.tmp());
                ir!(b, "  {clear} = xor {mem} {w}, {}", mem.k(-1));
                ir!(b, "  {whole} = bitcast {mem} {clear} to i{bits}");
                ir!(b, "  {all} = icmp eq i{bits} {whole}, 0");
                ir!(b, "  {r} = zext i1 {all} to i8");
                r.into()
            }
            SimdRv::MaskQuery(q) => {
                let m = self.emit_mask(b, &args[0], n, lane);
                match q {
                    SimdOp::Any | SimdOp::All => {
                        let red = if q == SimdOp::Any { "or" } else { "and" };
                        let c = self.emit_reduce(b, red, n, "i1", m);
                        let r = b.tmp();
                        ir!(b, "  {r} = zext i1 {c} to i8");
                        r.into()
                    }
                    SimdOp::Bits => Self::emit_mask_bits(b, n, m).into(),
                    // `mask_count` counts the set lanes; `mask_first`'s lane is the lowest set
                    // one.
                    _ => {
                        let bits = Self::emit_mask_bits(b, n, m);
                        let op = if q == SimdOp::Count {
                            BitsOp::CountOnes
                        } else {
                            BitsOp::TrailingZeros
                        };
                        self.emit_bits(b, 0, op, IntTy::U64, &[bits.into()])
                    }
                }
            }
            _ => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.emit_operand(b, a));
                }
                self.emit_simd_values(b, op, (n, lane), &vals)
            }
        };
        if let MirTy::Mask(..) = dst_ty {
            let mem = self.ir(*dst_ty);
            let wide = b.tmp();
            ir!(b, "  {wide} = sext {m1} {r} to {mem}");
            Self::store(b, mem, wide, dst);
        } else {
            Self::store(b, self.ir(*dst_ty), r, dst);
        }
    }

    /// `emit_simd` of an operation over the values `vs` of its operands: its result, a `Bool`
    /// as an `i8` and a `Mask` as `<n x i1>`.
    fn emit_simd_values(
        &mut self,
        b: &mut Body<'a>,
        op: SimdRv,
        (n, lane): (u32, Lane),
        vs: &[Val<'a>],
    ) -> Val<'a> {
        let et = llvm_lane_ty(lane);
        let vt = Shaped { n, t: et };
        let int = || match lane {
            Lane::Int(it) => it,
            Lane::Float(_) => unreachable!("an integer operation on float lanes"),
        };
        let any = |me: &mut Self, b: &mut Body<'a>, m: Tmp| {
            let c = me.emit_reduce(b, "or", n, "i1", m);
            let r = b.tmp();
            ir!(b, "  {r} = zext i1 {c} to i8");
            r.into()
        };
        let r = b.tmp();
        match op {
            SimdRv::Splat => {
                let one = b.tmp();
                ir!(
                    b,
                    "  {one} = insertelement {vt} poison, {et} {}, i64 0",
                    vs[0]
                );
                ir!(
                    b,
                    "  {r} = shufflevector {vt} {one}, {vt} poison, {} zeroinitializer",
                    vt.of("i32")
                );
            }
            SimdRv::Extract => ir!(b, "  {r} = extractelement {vt} {}, i64 {}", vs[0], vs[1]),
            SimdRv::Insert => ir!(
                b,
                "  {r} = insertelement {vt} {}, {et} {}, i64 {}",
                vs[0],
                vs[2],
                vs[1]
            ),
            SimdRv::Cmp(c) => {
                use SimdOp::{Eq, Gt, Le, Lt};
                let (inst, pred) = match lane {
                    // Ordered: a comparison with a NaN lane is false, as `float::compare`'s
                    // `None` is in the interpreter.
                    Lane::Float(_) => (
                        "fcmp",
                        match c {
                            Eq => "oeq",
                            Lt => "olt",
                            Le => "ole",
                            Gt => "ogt",
                            _ => "oge",
                        },
                    ),
                    Lane::Int(it) => (
                        "icmp",
                        match (c, it.signed()) {
                            (Eq, _) => "eq",
                            (Lt, true) => "slt",
                            (Lt, false) => "ult",
                            (Le, true) => "sle",
                            (Le, false) => "ule",
                            (Gt, true) => "sgt",
                            (Gt, false) => "ugt",
                            (_, true) => "sge",
                            (_, false) => "uge",
                        },
                    ),
                };
                ir!(b, "  {r} = {inst} {pred} {vt} {}, {}", vs[0], vs[1]);
            }
            SimdRv::Reduce(red) => {
                return self
                    .emit_simd_reduce(b, red, (n, lane), vs[0].clone())
                    .into();
            }
            SimdRv::Reverse => {
                let idx: Vec<String> = (0..n).rev().map(|k| format!("i32 {k}")).collect();
                ir!(
                    b,
                    "  {r} = shufflevector {vt} {}, {vt} poison, {} <{}>",
                    vs[0],
                    vt.of("i32"),
                    idx.join(", ")
                );
            }
            SimdRv::Lookup16(tn) => return self.emit_lookup16(b, n, tn, &vs[0], &vs[1]).into(),
            SimdRv::Madd(sat) => return self.emit_madd(b, n, sat, &vs[0], &vs[1]),
            // The operand's bytes at the target's lanes: LLVM's `bitcast` is the in-memory
            // reinterpretation, which on a little-endian target (x86-64, AArch64) is the
            // little-endian byte image `simd_bitcast` is defined by. A big-endian target would
            // need each lane byte-swapped (`@llvm.bswap`) before the cast and after it.
            SimdRv::Bitcast(m, to) => ir!(
                b,
                "  {r} = bitcast {vt} {} to {}",
                vs[0],
                Shaped {
                    n: m,
                    t: llvm_lane_ty(to)
                }
            ),
            SimdRv::Wrap(o) => ir!(b, "  {r} = {} {vt} {}, {}", overflow_name(o), vs[0], vs[1]),
            SimdRv::Overflows(o) => {
                let (_, ovf) = self.emit_overflow(b, n, o, int(), &vs[0], &vs[1]);
                return any(self, b, ovf);
            }
            SimdRv::Bit(bit) => {
                let inst = match bit {
                    BitOp::And => "and",
                    BitOp::Or => "or",
                    BitOp::Xor => "xor",
                    BitOp::Shl => "shl",
                    BitOp::Shr if int().signed() => "ashr",
                    BitOp::Shr => "lshr",
                };
                ir!(b, "  {r} = {inst} {vt} {}, {}", vs[0], vs[1]);
            }
            // Unsigned, a negative amount of a signed type is past `bits` too.
            SimdRv::BadShift => {
                let bits = vt.k(int().bits());
                ir!(b, "  {r} = icmp uge {vt} {}, {bits}", vs[0]);
                return any(self, b, r);
            }
            SimdRv::Not => ir!(b, "  {r} = xor {vt} {}, {}", vs[0], vt.k(-1)),
            SimdRv::Sat(s) => return self.emit_saturating(b, n, s, int(), &vs[0], &vs[1]),
            SimdRv::Bits(op) => return self.emit_bits(b, n, op, int(), vs),
            SimdRv::Float(f) => {
                let Lane::Float(ft) = lane else {
                    unreachable!("a float operation on integer lanes")
                };
                return self.emit_float_op(b, n, f, ft, vs).0.into();
            }
            SimdRv::Convert(kind, to) => {
                return self.emit_convert(b, n, kind, lane_num(lane), lane_num(to), vs[0].clone());
            }
            SimdRv::Exact(to) => {
                let (ok, _) = self.emit_try(b, n, lane_num(lane), lane_num(to), vs[0].clone());
                let all = self.emit_reduce(b, "and", n, "i1", ok);
                ir!(b, "  {r} = zext i1 {all} to i8");
            }
            SimdRv::Load => ir!(
                b,
                "  {r} = load {vt}, ptr {}, align {}",
                vs[0],
                lane.bytes()
            ),
            SimdRv::Select | SimdRv::MaskQuery(_) => unreachable!("masks are read by `emit_simd`"),
        }
        r.into()
    }

    /// `simd_lookup16` of the `n`-lane byte vector `v` in the `tn`-lane table `t`: the indices
    /// masked to a nibble, so the result is the built-in's on every target (`pshufb`'s zeroing
    /// bit and `tbl`'s zero past 15 never apply), then the target's byte shuffle where `isa`
    /// has one (decision 7490): one per 64 lanes with AVX-512BW, per 32 with AVX2, per 16 with
    /// SSSE3 or AArch64's `tbl`, a 16-lane table repeated to the instruction's width and an
    /// `n`-lane one cut to it, the parts joined by `shufflevector`s. Without one, at an x86
    /// level with SSE2 (the x86-64 baseline) the select tree of `emit_lookup16_select`, but for
    /// indices the optimiser makes constant (`llvm.is.constant`), where LLVM folds the chain to
    /// one shuffle and the tree's staged splats to more; elsewhere generic IR
    /// (`emit_lookup16_chain`).
    fn emit_lookup16(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        tn: u32,
        v: &Val<'a>,
        t: &Val<'a>,
    ) -> Tmp {
        let vt = Shaped { n, t: "i8" };
        let idx = b.tmp();
        ir!(b, "  {idx} = and {vt} {v}, {}", vt.k(15));
        let isa = self.fn_isa;
        let (intr, w) = if isa.avx512bw && n >= 64 {
            (Intrinsic::Pshufb { n: 64 }, 64)
        } else if isa.avx2 && n >= 32 {
            (Intrinsic::Pshufb { n: 32 }, 32)
        } else if isa.ssse3 {
            (Intrinsic::Pshufb { n: 16 }, 16)
        } else if isa.neon {
            (Intrinsic::Tbl1, 16)
        } else if isa.sse2 {
            let chain = Self::emit_lookup16_chain(b, n, tn, idx, t);
            let tree = Self::emit_lookup16_select(b, n, tn, idx, t);
            let known = Intrinsic::IsConstant { n };
            self.intrinsics.insert(known);
            let (k, r) = (b.tmp(), b.tmp());
            ir!(b, "  {k} = call i1 @{known}({vt} {idx})");
            ir!(b, "  {r} = select i1 {k}, {vt} {chain}, {vt} {tree}");
            return r;
        } else {
            return Self::emit_lookup16_chain(b, n, tn, idx, t);
        };
        self.intrinsics.insert(intr);
        let wt = Shaped { n: w, t: "i8" };
        let repeated =
            (tn == 16 && w > 16).then(|| Self::byte_lanes(b, t, 16, (0..w).map(|k| k % 16)));
        let mut parts = Vec::with_capacity((n / w) as usize);
        for at in (0..n).step_by(w as usize) {
            let table = match repeated {
                Some(r) => r.to_string(),
                None if tn == w => t.to_string(),
                None => Self::byte_lanes(b, t, tn, at..at + w).to_string(),
            };
            let ix = if n == w {
                idx
            } else {
                Self::byte_lanes(b, idx, n, at..at + w)
            };
            let r = b.tmp();
            ir!(b, "  {r} = call {wt} @{intr}({wt} {table}, {wt} {ix})");
            parts.push(r);
        }
        Self::joined(b, parts, wt)
    }

    /// `simd_lookup16` of the masked indices `idx` at an x86 level without `pshufb` (decision
    /// 14165): a select tree, branch free, over the sixteen splats of the table's lanes, by the
    /// indices' bits from the lowest, each select `lo ^ (m & (lo ^ hi))` with `m` the lanes
    /// whose bit is set: per 16 lanes fifteen selects and four masks, and per 16-lane chunk of
    /// the table 22 shuffles making its splats. With an `n`-lane table, a lane's splat is of
    /// its own chunk's lane.
    fn emit_lookup16_select(b: &mut Body<'a>, n: u32, tn: u32, idx: Tmp, t: &Val<'a>) -> Tmp {
        let vt = Shaped { n, t: "i8" };
        // Chunk `c`'s splats: its bytes doubled into words (two `punpck*bw`), the words into
        // dwords (four `punpck*wd`), each dword spread (sixteen `pshufd`). The bitcasts keep
        // LLVM from merging the steps into a shuffle a splat, which it selects as two shuffles
        // each (34 a chunk; alternate-casei-ru under `WEIR_CPU=none`, its Teddy round making
        // the splats every call, 72.4 instructions and 18.6 cycles a byte against 62.9 and
        // 15.8 so, and the chain's 62.0 and 22.5).
        let (words, dwords) = (Shaped { n: 8, t: "i16" }, Shaped { n: 4, t: "i32" });
        let splats = |b: &mut Body<'a>, c: u32| {
            let mut out = Vec::with_capacity(16);
            for half in 0..2 {
                let x = Self::byte_lanes(b, t, tn, (0..16).map(|k| 16 * c + 8 * half + k / 2));
                let w = b.tmp();
                ir!(b, "  {w} = bitcast <16 x i8> {x} to {words}");
                for quarter in 0..2 {
                    let y = Self::lanes_of(b, w, words, (0..8).map(|k| 4 * quarter + k / 2));
                    let d = b.tmp();
                    ir!(b, "  {d} = bitcast {words} {y} to {dwords}");
                    for lane in 0..4 {
                        let z = Self::lanes_of(b, d, dwords, (0..4).map(|_| lane));
                        let s = b.tmp();
                        ir!(b, "  {s} = bitcast {dwords} {z} to <16 x i8>");
                        out.push(s);
                    }
                }
            }
            out
        };
        let chunks: Vec<Vec<Tmp>> = (0..tn / 16).map(|c| splats(b, c)).collect();
        let ct = Shaped { n: 16, t: "i8" };
        let mut level: Vec<Tmp> = (0..16)
            .map(|j| {
                let parts = (0..n / 16).map(|c| chunks[c as usize % chunks.len()][j]);
                Self::joined(b, parts.collect(), ct)
            })
            .collect();
        for bit in 0..4 {
            let (on, set, m) = (b.tmp(), b.tmp(), b.tmp());
            ir!(b, "  {on} = and {vt} {idx}, {}", vt.k(1 << bit));
            ir!(b, "  {set} = icmp ne {vt} {on}, zeroinitializer");
            ir!(b, "  {m} = sext <{n} x i1> {set} to {vt}");
            level = (level.chunks(2))
                .map(|p| {
                    let (d, s, r) = (b.tmp(), b.tmp(), b.tmp());
                    ir!(b, "  {d} = xor {vt} {}, {}", p[0], p[1]);
                    ir!(b, "  {s} = and {vt} {m}, {d}");
                    ir!(b, "  {r} = xor {vt} {}, {s}", p[0]);
                    r
                })
                .collect();
        }
        level[0]
    }

    /// `simd_lookup16` of the masked indices `idx` as generic IR: per chunk of at most 32
    /// lanes the chain of `extractelement` from a 16-lane table and `insertelement`, which
    /// LLVM's x86 backend selects as `pshufb` per 16 lanes at SSSE3 and as one `vpshufb ymm`
    /// per 32 at AVX2 only with one 16-lane table or constant indices (research/simd-codecs.md
    /// §3), and as sixteen byte loads per 16 lanes without SSSE3 (the x86-64 baseline takes it
    /// only for constant indices, `emit_lookup16`). With an `n`-lane table, lane
    /// `k` reads the 16-lane slice of `t` its 16-lane chunk is (decision 7481).
    fn emit_lookup16_chain(b: &mut Body<'a>, n: u32, tn: u32, idx: Tmp, t: &Val<'a>) -> Tmp {
        let vt = Shaped { n, t: "i8" };
        let tables: Vec<String> = if tn == 16 {
            vec![t.to_string()]
        } else {
            (0..n / 16)
                .map(|c| Self::byte_lanes(b, t, n, 16 * c..16 * c + 16).to_string())
                .collect()
        };
        let ct = Shaped {
            n: n.min(32),
            t: "i8",
        };
        let mut chunks = Vec::new();
        for base in (0..n).step_by(ct.n as usize) {
            let mut acc: Option<Tmp> = None;
            for k in 0..ct.n {
                let table = &tables[((base + k) / 16) as usize % tables.len()];
                let (i, x, r) = (b.tmp(), b.tmp(), b.tmp());
                ir!(b, "  {i} = extractelement {vt} {idx}, i64 {}", base + k);
                ir!(b, "  {x} = extractelement <16 x i8> {table}, i8 {i}");
                let into = acc.map_or_else(|| "poison".to_string(), |a| a.to_string());
                ir!(b, "  {r} = insertelement {ct} {into}, i8 {x}, i64 {k}");
                acc = Some(r);
            }
            chunks.push(acc.expect("a chunk of at least 16 lanes"));
        }
        Self::joined(b, chunks, ct)
    }

    /// The lanes `lanes` of the `m`-lane byte vector `x`, in order: one `shufflevector`.
    fn byte_lanes(
        b: &mut Body<'a>,
        x: impl Display,
        m: u32,
        lanes: impl ExactSizeIterator<Item = u32>,
    ) -> Tmp {
        Self::lanes_of(b, x, Shaped { n: m, t: "i8" }, lanes)
    }

    /// The lanes `lanes` of the vector `x` of shape `xt`, in order: one `shufflevector`.
    fn lanes_of(
        b: &mut Body<'a>,
        x: impl Display,
        xt: Shaped,
        lanes: impl ExactSizeIterator<Item = u32>,
    ) -> Tmp {
        let n = lanes.len();
        let lanes: Vec<String> = lanes.map(|k| format!("i32 {k}")).collect();
        let r = b.tmp();
        ir!(
            b,
            "  {r} = shufflevector {xt} {x}, {xt} poison, <{n} x i32> <{}>",
            lanes.join(", ")
        );
        r
    }

    /// The vectors `parts`, each of shape `pt`, laid end to end, two at a time by
    /// `shufflevector`.
    fn joined(b: &mut Body<'a>, mut parts: Vec<Tmp>, mut pt: Shaped) -> Tmp {
        while parts.len() > 1 {
            let w = pt.n;
            let lanes: Vec<String> = (0..2 * w).map(|k| format!("i32 {k}")).collect();
            let lanes = lanes.join(", ");
            parts = (parts.chunks(2))
                .map(|p| {
                    let r = b.tmp();
                    ir!(
                        b,
                        "  {r} = shufflevector {pt} {}, {pt} {}, <{} x i32> <{lanes}>",
                        p[0],
                        p[1],
                        2 * w
                    );
                    r
                })
                .collect();
            pt.n *= 2;
        }
        parts[0]
    }

    /// `simd_madd` of the `n`-lane `i16` vectors `x`, `y` (`sat` clear) or
    /// `simd_saturating_madd` of the `u8` vector `x` by the `i8` vector `y` (`sat` set), into
    /// `n / 2` lanes. Where `isa` has the x86 instruction, it (decision 7515): `pmaddwd` with
    /// SSE2 and `pmaddubsw` with SSSE3 per 16 bytes, either per 32 with AVX2 and per 64 with
    /// AVX-512BW, the operands cut to its width and the sums joined. LLVM selects `pmaddwd` from
    /// the generic form too, but not with constant multipliers, which it strength-reduces to
    /// shifts and adds (four instructions for one), nor `pmaddubsw` at all. Otherwise (AArch64,
    /// `--emit-llvm`, an operand narrower than the instruction) generic IR, per 32 bytes of
    /// operand: each operand's even and odd lanes by `shufflevector`, widened (the `u8` operand
    /// zero-extended, the others sign-extended), multiplied exactly (a `u8` by an `i8` lies in
    /// -32640..=32385), and the two products added by `add`, which wraps, or `@llvm.sadd.sat`;
    /// the parts joined (LLVM selects no `pmaddwd` from a 64-byte form whole).
    fn emit_madd(
        &mut self,
        b: &mut Body<'a>,
        n: u32,
        sat: bool,
        x: &Val<'a>,
        y: &Val<'a>,
    ) -> Val<'a> {
        let isa = self.fn_isa;
        let (from, to, lane_bytes) = if sat {
            ("i8", "i16", 1)
        } else {
            ("i16", "i32", 2)
        };
        let narrow = if sat { isa.ssse3 } else { isa.sse2 };
        let size = n * lane_bytes;
        let bytes = if isa.avx512bw && size >= 64 {
            64
        } else if isa.avx2 && size >= 32 {
            32
        } else if narrow && size >= 16 {
            16
        } else {
            0
        };
        let vt = Shaped { n, t: from };
        if bytes > 0 {
            let intr = Intrinsic::Pmadd { sat, bytes };
            self.intrinsics.insert(intr);
            let w = bytes / lane_bytes;
            let (wt, rt) = (Shaped { n: w, t: from }, Shaped { n: w / 2, t: to });
            let mut parts = Vec::with_capacity((n / w) as usize);
            for at in (0..n).step_by(w as usize) {
                let (xa, ya) = if n == w {
                    (x.to_string(), y.to_string())
                } else {
                    let xa = Self::lanes_of(b, x, vt, at..at + w);
                    (
                        xa.to_string(),
                        Self::lanes_of(b, y, vt, at..at + w).to_string(),
                    )
                };
                let r = b.tmp();
                ir!(b, "  {r} = call {rt} @{intr}({wt} {xa}, {wt} {ya})");
                parts.push(r);
            }
            return Self::joined(b, parts, rt).into();
        }
        let x_ext = if sat { "zext" } else { "sext" };
        let c = n.min(32 / lane_bytes);
        let h = c / 2;
        let (ht, wt) = (Shaped { n: h, t: from }, Shaped { n: h, t: to });
        let mut parts = Vec::with_capacity((n / c) as usize);
        for at in (0..n).step_by(c as usize) {
            let mut products = Vec::with_capacity(2);
            for odd in 0..2 {
                let lanes: Vec<String> = (0..h)
                    .map(|k| format!("i32 {}", at + 2 * k + odd))
                    .collect();
                let lanes = lanes.join(", ");
                let mut wide = Vec::with_capacity(2);
                for (v, ext) in [(x, x_ext), (y, "sext")] {
                    let (half, ext_v) = (b.tmp(), b.tmp());
                    ir!(
                        b,
                        "  {half} = shufflevector {vt} {v}, {vt} poison, <{h} x i32> <{lanes}>"
                    );
                    ir!(b, "  {ext_v} = {ext} {ht} {half} to {wt}");
                    wide.push(ext_v);
                }
                let p = b.tmp();
                ir!(b, "  {p} = mul {wt} {}, {}", wide[0], wide[1]);
                products.push(p);
            }
            let (p, q, r) = (products[0], products[1], b.tmp());
            if sat {
                let intr = Intrinsic::Sat {
                    sign: 's',
                    op: "add",
                    ty: "i16",
                    n: h,
                };
                self.intrinsics.insert(intr);
                ir!(b, "  {r} = call {wt} @{intr}({wt} {p}, {wt} {q})");
            } else {
                ir!(b, "  {r} = add {wt} {p}, {q}");
            }
            parts.push(r);
        }
        Self::joined(b, parts, wt).into()
    }

    /// `simd_reduce_*` of `v`: an integer reduction by `llvm.vector.reduce`, whose order no
    /// result depends on; a float one pairwise, lane `k` with lane `k + h` at each halving
    /// width `h`, which is the interpreter's order, so the sum is the same at every level.
    fn emit_simd_reduce(
        &mut self,
        b: &mut Body<'a>,
        red: SimdOp,
        (n, lane): (u32, Lane),
        v: Val<'a>,
    ) -> Tmp {
        let ft = match lane {
            Lane::Int(it) => {
                let signed = it.signed();
                let name = match red {
                    SimdOp::ReduceAdd => "add",
                    SimdOp::ReduceMin if signed => "smin",
                    SimdOp::ReduceMin => "umin",
                    SimdOp::ReduceMax if signed => "smax",
                    SimdOp::ReduceMax => "umax",
                    SimdOp::ReduceAnd => "and",
                    SimdOp::ReduceOr => "or",
                    _ => "xor",
                };
                return self.emit_reduce(b, name, n, llvm_int_ty(it), v);
            }
            Lane::Float(ft) => ft,
        };
        let fop = match red {
            SimdOp::ReduceAdd => FloatOp::Add,
            SimdOp::ReduceMin => FloatOp::Min,
            _ => FloatOp::Max,
        };
        let et = llvm_float_ty(ft);
        let (mut w, mut cur) = (n, v);
        while w > 1 {
            let h = w / 2;
            let wt = Shaped { n: w, t: et };
            let ix = Shaped { n: h, t: "i32" };
            let half = |from: u32| {
                let idx: Vec<String> = (from..from + h).map(|k| format!("i32 {k}")).collect();
                idx.join(", ")
            };
            let (lo, hi) = (b.tmp(), b.tmp());
            ir!(
                b,
                "  {lo} = shufflevector {wt} {cur}, {wt} poison, {ix} <{}>",
                half(0)
            );
            ir!(
                b,
                "  {hi} = shufflevector {wt} {cur}, {wt} poison, {ix} <{}>",
                half(h)
            );
            cur = self
                .emit_float_op(b, h, fop, ft, &[lo.into(), hi.into()])
                .0
                .into();
            w = h;
        }
        let r = b.tmp();
        ir!(b, "  {r} = extractelement <1 x {et}> {cur}, i64 0");
        r
    }
}

/// A lane type as a conversion's endpoint.
fn lane_num(lane: Lane) -> NumTy {
    match lane {
        Lane::Int(it) => NumTy::Int(it),
        Lane::Float(ft) => NumTy::Float(ft),
    }
}
