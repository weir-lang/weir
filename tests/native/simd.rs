//! Explicit SIMD natively (systems.md §18, design decision 71) where the corpus does not pin
//! it: every vector operation at several lane types and counts, and every vector panic site,
//! each built at -O0 and -O2 against the interpreter; and the one-to-one lowering of a
//! tag-group probe.

use super::{all_in_slice, in_slice};

/// Every `SimdOp`, lane-wise scalar built-in and lane-wise conversion matches the interpreter
/// lane for lane, and each `[p]` vector site panics where it does, with its message.
#[test]
fn simd_ops_differential() {
    all_in_slice(&[
        ("simd_ints.w", include_str!("simd_ints.w")),
        ("simd_floats.w", include_str!("simd_floats.w")),
        ("simd_traps.w", include_str!("simd_traps.w")),
        ("simd_codec.w", include_str!("simd_codec.w")),
        ("simd_shifts.w", include_str!("simd_shifts.w")),
        ("simd_recast.w", include_str!("simd_recast.w")),
        ("simd_lookup.w", include_str!("simd_lookup.w")),
        ("simd_madd.w", include_str!("simd_madd.w")),
        ("simd_all.w", include_str!("simd_all.w")),
    ]);
}

/// `mask_bits(simd_eq(simd_load<Simd[16] u8>(s, i), simd_splat<Simd[16] u8>(h)))` is one
/// vector compare and one mask-to-bits cast, which x86-64 selects as `pcmpeqb` and `pmovmskb`.
#[test]
fn simd_tag_probe_lowers_one_to_one() {
    let inside = in_slice("simd_probe.w", include_str!("simd_probe.w"));
    for want in ["icmp eq <16 x i8>", "bitcast <16 x i1>"] {
        assert!(inside.ir.contains(want), "no `{want}` in:\n{}", inside.ir);
    }
}

/// The vector byte windows (systems.md §18.7): `simd_windows.w` loads and stores every lane
/// width in both byte orders, a `Str` window and two `[p]` sites past the end, matching the
/// interpreter at -O0 and -O2; its 32-lane `u8` load from a `&Slice u8` view is one unaligned
/// vector load from the view's address, no copy.
#[test]
fn simd_byte_windows() {
    let inside = in_slice("simd_windows.w", include_str!("simd_windows.w"));
    let one = inside.ir.lines().any(|l| {
        l.contains("= load <32 x i8>, ptr %") && l.ends_with("align 1") && !l.contains("%loc.")
    });
    assert!(one, "no unaligned `<32 x i8>` load in:\n{}", inside.ir);
    for want in [
        "@llvm.bswap.v4i32",
        "@llvm.bswap.v2i64",
        "@llvm.bswap.v8i16",
    ] {
        assert!(inside.ir.contains(want), "no `{want}` in:\n{}", inside.ir);
    }
}

/// systems.md §18.7: `simd_lookup16`'s generic IR (`--emit-llvm`'s, and a target's without the
/// byte shuffle, decision 7490) is selected as one `pshufb` per 16 lanes at x86-64-v2, one
/// `vpshufb` per 32 lanes (a `ymm` one past 16) at x86-64-v3 and one `tbl` per 16 on AArch64,
/// at 16, 32 and 64 lanes, one 16-lane table for every 16 lanes; `carryless_mul(m,
/// u64::MAX)` as `vpclmulqdq` with `+pclmul` and the shift-and-XOR prefix without it. A build
/// for x86-64-v3 with `+pclmul` runs `simd_codec.w` to one of its explored outcomes, as the
/// baseline build in `simd_ops_differential` does. Each function is measured whole: made
/// external, so -O2 does not inline it into `main`.
#[test]
fn codec_builtins_select_their_instructions() {
    use super::common::Scratch;
    use super::{Bin, Device, emit_ir};
    use weir::native::{BuildOpts, Feature, OptLevel, Target};
    let src = include_str!("simd_codec.w");
    let ir = external(&emit_ir(src), &["look", "prefix_xor.", "lo_table."]);
    let dir = Scratch::new("native-codec");
    let file = dir.join("codec.ll");
    std::fs::write(&file, &ir).expect("write the IR");
    let asm = |args: &[&str]| clang_asm(&file, args);
    let a64 = asm(&["--target=aarch64-linux-gnu"]);
    for (name, tbl) in [("look16", 1), ("look32", 2), ("look64", 4)] {
        assert_eq!(asm_count(&a64, name, "tbl", ""), tbl, "AArch64 `{name}`");
    }
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let v2 = asm(&["-march=x86-64-v2"]);
    let v3 = asm(&["-march=x86-64-v3"]);
    for (name, sse, avx, ymm) in [
        ("look16", 1, 1, 0),
        ("look32", 2, 1, 1),
        ("look64", 4, 2, 2),
    ] {
        assert_eq!(
            asm_count(&v2, name, "pshufb", ""),
            sse,
            "x86-64-v2 `{name}`"
        );
        assert_eq!(
            asm_count(&v3, name, "vpshufb", ""),
            avx,
            "x86-64-v3 `{name}`"
        );
        assert_eq!(
            asm_count(&v3, name, "vpshufb", "ymm"),
            ymm,
            "x86-64-v3 `{name}`"
        );
    }
    let pclmul = asm(&["-march=x86-64-v3", "-mpclmul"]);
    assert_eq!(asm_count(&pclmul, "prefix_xor", "vpclmulqdq", ""), 1);
    assert_eq!(asm_count(&v3, "prefix_xor", "vpclmulqdq", ""), 0);
    // The literal table is a constant vector loaded from read-only data, not stored to the stack
    // and loaded back.
    let table = asm_body(&v3, "lo_table");
    assert!(table.contains(".LCPI") && !table.contains("rsp"), "{table}");
    let features = [Feature {
        name: "pclmul".into(),
        on: true,
    }];
    let opts = BuildOpts {
        opt: OptLevel::O2,
        target: Target {
            cpu: Some("x86-64-v3"),
            features: &features,
        },
        ..BuildOpts::O0
    };
    let out = Bin::compile(&ir, opts).run(Device::Sim, &[]);
    let got = String::from_utf8_lossy(&out.stdout);
    assert!(
        [-2505899903071617531i64, 4397114207933554929]
            .iter()
            .any(|v| got == format!("outcome: value {v}\ntrace: \n")),
        "{got}"
    );
}

/// Decisions 7480 and 7481: `simd_bitcast` is one `bitcast`, no instruction (`words`, `floats`
/// and `ints` return their argument's register, clearing only the `eax` every weir function
/// returns beside its value); as generic IR, a lookup in a table per 16 lanes is one `pshufb`
/// per 16 lanes at x86-64-v2 and one `tbl` per 16 on AArch64, at 16, 32 and 64 lanes, and with
/// constant indices (`pack`, base64's packing shuffle) one `vpshufb ymm` at x86-64-v3 (variable
/// ones need the target's instruction, decision 7490). Each function is measured whole: made
/// external, so -O2 does not inline it.
#[test]
fn recast_builtins_select_their_instructions() {
    use super::common::Scratch;
    use super::emit_ir;
    let src = include_str!("simd_recast.w");
    let ir = external(
        &emit_ir(src),
        &["words.", "floats.", "ints.", "chunk", "pack."],
    );
    let dir = Scratch::new("native-recast");
    let file = dir.join("recast.ll");
    std::fs::write(&file, &ir).expect("write the IR");
    let a64 = clang_asm(&file, &["--target=aarch64-linux-gnu"]);
    for (name, tbl) in [("chunk16", 1), ("chunk32", 2), ("chunk64", 4), ("pack", 2)] {
        assert_eq!(asm_count(&a64, name, "tbl", ""), tbl, "AArch64 `{name}`");
    }
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let v2 = clang_asm(&file, &["-march=x86-64-v2"]);
    for (name, sse) in [("chunk16", 1), ("chunk32", 2), ("chunk64", 4), ("pack", 2)] {
        assert_eq!(
            asm_count(&v2, name, "pshufb", ""),
            sse,
            "x86-64-v2 `{name}`"
        );
    }
    let v3 = clang_asm(&file, &["-march=x86-64-v3"]);
    let body = asm_body(&v3, "pack");
    assert_eq!(asm_count(&v3, "pack", "vpshufb", "ymm"), 1, "{body}");
    assert_eq!(asm_count(&v3, "pack", "vpshufb", ""), 1, "{body}");
    for name in ["words", "floats", "ints"] {
        let body = asm_body(&v3, name);
        let ops: Vec<&str> = (body.lines())
            .filter_map(|l| l.split_whitespace().next())
            .filter(|op| !op.starts_with('.') && !op.ends_with(':') && !op.starts_with('#'))
            .collect();
        assert_eq!(ops, ["retq"], "x86-64-v3 `{name}`:\n{body}");
    }
}

/// Decision 7490: built for a target whose clang predefines `__SSSE3__` or `__AVX2__`,
/// `simd_lookup16` is the target's byte shuffle (`@llvm.x86.ssse3.pshuf.b.128`,
/// `@llvm.x86.avx2.pshuf.b`), and `simd_lookup.w` (every form: variable and constant indices,
/// one 16-lane table and one per 16 lanes, at 16, 32 and 64 lanes), `simd_codec.w` and
/// `simd_recast.w` match the interpreter at -O0 and -O2 built for x86-64-v2 and x86-64-v3; the
/// baseline build (generic IR) is `simd_ops_differential`'s.
#[test]
fn lookup16_by_target_differential() {
    use super::{analysis, common, inside_at};
    use weir::native::Target;
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let files = [
        ("simd_lookup.w", include_str!("simd_lookup.w")),
        ("simd_codec.w", include_str!("simd_codec.w")),
        ("simd_recast.w", include_str!("simd_recast.w")),
    ];
    let cases: Vec<_> = (files.iter())
        .flat_map(|&(label, src)| ["x86-64-v2", "x86-64-v3"].map(|cpu| (label, src, cpu)))
        .collect();
    common::par_map(&cases, |&(label, src, cpu)| {
        let target = Target {
            cpu: Some(cpu),
            features: &[],
        };
        inside_at(&format!("{label} at {cpu}"), &analysis(src), target);
    });
}

/// Decision 7490: each `simd_lookup16` of `simd_lookup.w`, emitted as `weir build` emits it for
/// the target, is one byte shuffle per instruction width: none at the x86-64 baseline (the
/// select tree, decision 14165); one `pshufb` per 16 lanes at x86-64-v2; one `vpshufb` per 32
/// at x86-64-v3, variable indices into a table per 16 lanes included (no generic shape was
/// selected so, decision 7481), `chunk32` being the index mask and one `vpshufb ymm`; one
/// `vpshufb zmm` per 64 at x86-64-v4 (assembly only: the host need not run AVX-512); one `tbl`
/// per 16 on AArch64 (cross-compiled, its features given). Each function is measured whole:
/// made external.
#[test]
fn lookup16_selects_one_instruction_per_target() {
    use super::common::Scratch;
    use super::emit_ir_for;
    use weir::native::{Isa, Target, target_isa};
    let dir = Scratch::new("native-lookup");
    let asm = |isa: Isa, args: &[&str]| {
        let ir = external(
            &emit_ir_for(include_str!("simd_lookup.w"), isa),
            &["var", "chunk", "const", "pack"],
        );
        let file = dir.join(format!("lookup{}.ll", args.join("")));
        std::fs::write(&file, &ir).expect("write the IR");
        clang_asm(&file, args)
    };
    // Name; `pshufb` at v2; `vpshufb` at v3, of them `ymm`; `tbl` on AArch64.
    let rows = [
        ("var16", 1, 1, 0, 1),
        ("var32", 2, 1, 1, 2),
        ("var64", 4, 2, 2, 4),
        ("chunk32", 2, 1, 1, 2),
        ("chunk64", 4, 2, 2, 4),
        ("const16", 1, 1, 0, 1),
        ("const32", 2, 1, 1, 2),
        ("const64", 4, 2, 2, 4),
        ("pack32", 2, 1, 1, 2),
        ("pack64", 4, 2, 2, 4),
    ];
    let neon = Isa {
        neon: true,
        ..Isa::default()
    };
    let a64 = asm(neon, &["--target=aarch64-linux-gnu"]);
    for (name, .., tbl) in rows {
        assert_eq!(asm_count(&a64, name, "tbl", ""), tbl, "AArch64 `{name}`");
    }
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let level = |cpu: &str| {
        let isa = target_isa(Target {
            cpu: Some(cpu),
            features: &[],
        });
        asm(isa.expect("clang's macros"), &[&format!("-march={cpu}")])
    };
    let (base, v2, v3, v4) = (
        level("x86-64"),
        level("x86-64-v2"),
        level("x86-64-v3"),
        level("x86-64-v4"),
    );
    for (name, sse, avx, ymm, _) in rows {
        assert_eq!(asm_count(&base, name, "pshufb", ""), 0, "x86-64 `{name}`");
        assert_eq!(
            asm_count(&v2, name, "pshufb", ""),
            sse,
            "x86-64-v2 `{name}`"
        );
        assert_eq!(
            asm_count(&v3, name, "vpshufb", ""),
            avx,
            "x86-64-v3 `{name}`"
        );
        assert_eq!(
            asm_count(&v3, name, "vpshufb", "ymm"),
            ymm,
            "x86-64-v3 `{name}`"
        );
        let zmm = usize::from(name.ends_with("64"));
        assert_eq!(
            asm_count(&v4, name, "vpshufb", "zmm"),
            zmm,
            "x86-64-v4 `{name}`"
        );
    }
    let body = asm_body(&v3, "chunk32");
    let ops: Vec<&str> = (body.lines())
        .filter_map(|l| l.split_whitespace().next())
        .filter(|op| !op.starts_with('.') && !op.ends_with(':') && !op.starts_with('#'))
        .collect();
    assert_eq!(ops, ["vpand", "vpshufb", "retq"], "{body}");
}

/// Decisions 7515 and 7516: `simd_madd.w` (both multiply-adds at every width from 4 to 64
/// bytes, a wrapped and two clamped sums among them) and `simd_all.w` (`mask_all` as one
/// `ptest`) match the interpreter at -O0 and -O2 built for x86-64-v2 (SSSE3's `pmaddubsw`,
/// SSE4.1's `ptest`) and x86-64-v3 (AVX2's); the baseline build is `simd_ops_differential`'s.
#[test]
fn madd_and_mask_all_by_target_differential() {
    use super::{analysis, common, inside_at};
    use weir::native::Target;
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let files = [
        ("simd_madd.w", include_str!("simd_madd.w")),
        ("simd_all.w", include_str!("simd_all.w")),
    ];
    let cases: Vec<_> = (files.iter())
        .flat_map(|&(label, src)| ["x86-64-v2", "x86-64-v3"].map(|cpu| (label, src, cpu)))
        .collect();
    common::par_map(&cases, |&(label, src, cpu)| {
        let target = Target {
            cpu: Some(cpu),
            features: &[],
        };
        inside_at(&format!("{label} at {cpu}"), &analysis(src), target);
    });
}

/// Decision 7516: `mask_all` of a compare whose `mask_bits` a cold path reads, emitted for the
/// target, is one `ptest` and a flag read at x86-64-v2 and v3, at 16, 32 and 64 lanes (two
/// `ymm` registers `vpor`ed at 64), no `pmovmskb` before the branch; as the `i1` reduction
/// (`--emit-llvm`'s IR, and the baseline's, which has no `ptest`) it shares the cold path's
/// `pmovmskb` and compares it with -1 at v3, three instructions more. Each function is measured
/// whole: made external.
#[test]
fn mask_all_is_one_ptest() {
    use super::common::Scratch;
    use super::emit_ir_for;
    use weir::native::{Isa, Target, target_isa};
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let dir = Scratch::new("native-all");
    let asm = |isa: Isa, cpu: &str| {
        let ir = external(&emit_ir_for(include_str!("simd_all.w"), isa), &["first"]);
        let file = dir.join(format!("all{}{}.ll", cpu, isa.sse41));
        std::fs::write(&file, &ir).expect("write the IR");
        clang_asm(&file, &[&format!("-march={cpu}")])
    };
    let level = |cpu: &str| {
        let isa = target_isa(Target {
            cpu: Some(cpu),
            features: &[],
        });
        asm(isa.expect("clang's macros"), cpu)
    };
    // The mnemonics of `name` up to its first conditional jump.
    let hot = |asm: &str, name: &str| -> Vec<String> {
        (asm_body(asm, name).lines())
            .filter_map(|l| l.split_whitespace().next())
            .filter(|op| !op.starts_with('.') && !op.ends_with(':') && !op.starts_with('#'))
            .take_while(|op| !op.starts_with('j'))
            .map(str::to_string)
            .collect()
    };
    for (cpu, test) in [("x86-64-v2", "ptest"), ("x86-64-v3", "vptest")] {
        let target = level(cpu);
        for name in ["first16", "first32", "first64"] {
            let ops = hot(&target, name);
            assert_eq!(
                asm_count(&target, name, test, ""),
                1,
                "{cpu} `{name}`: {ops:?}"
            );
            let movmsk = ops.iter().any(|op| op.ends_with("movmskb"));
            assert!(!movmsk, "{cpu} `{name}` before its branch: {ops:?}");
        }
    }
    let generic = asm(Isa::default(), "x86-64-v3");
    let ops = hot(&generic, "first32");
    assert_eq!(
        ops,
        ["vpxor", "vpcmpeqb", "vpmovmskb", "cmpl"],
        "generic `first32`"
    );
}

/// Decision 7515: each multiply-add of `simd_madd.w`, emitted as `weir build` emits it for the
/// target, is one x86 instruction per instruction width: `simd_madd` one `pmaddwd` per 16
/// bytes at x86-64 and x86-64-v2, one `vpmaddwd` per 32 at x86-64-v3 and one `zmm` one per 64
/// at x86-64-v4 (assembly only); `simd_saturating_madd` none at the baseline (no SSSE3), one
/// `pmaddubsw` per 16 bytes at x86-64-v2, one `vpmaddubsw` per 32 at x86-64-v3 and one `zmm`
/// one per 64 at x86-64-v4 (the 8-lane form, below the instruction, stays generic); by
/// base64's constant multipliers each is that one instruction, where the generic IR
/// (`--emit-llvm`'s) is selected as shifts and adds. On AArch64 (generic IR) `simd_madd` is
/// one `smull` and one `smlal` per 16 bytes. Each function is measured whole: made external.
#[test]
fn madd_selects_one_instruction_per_target() {
    use super::common::Scratch;
    use super::emit_ir_for;
    use weir::native::{Isa, Target, target_isa};
    let dir = Scratch::new("native-madd");
    let asm = |isa: Isa, args: &[&str]| {
        let ir = external(
            &emit_ir_for(include_str!("simd_madd.w"), isa),
            &["words", "bytes"],
        );
        let file = dir.join(format!("madd{}.ll", args.join("")));
        std::fs::write(&file, &ir).expect("write the IR");
        clang_asm(&file, args)
    };
    let neon = Isa {
        neon: true,
        ..Isa::default()
    };
    let a64 = asm(neon, &["--target=aarch64-linux-gnu"]);
    for (name, smull) in [("words8", 1), ("words16", 2), ("words32", 4)] {
        let body = asm_body(&a64, name);
        let mull = asm_count(&a64, name, "smull", "") + asm_count(&a64, name, "smull2", "");
        let mlal = asm_count(&a64, name, "smlal", "") + asm_count(&a64, name, "smlal2", "");
        assert_eq!((mull, mlal), (smull, smull), "AArch64 `{name}`:\n{body}");
    }
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let level = |cpu: &str| {
        let isa = target_isa(Target {
            cpu: Some(cpu),
            features: &[],
        });
        asm(isa.expect("clang's macros"), &[&format!("-march={cpu}")])
    };
    let (base, v2, v3, v4) = (
        level("x86-64"),
        level("x86-64-v2"),
        level("x86-64-v3"),
        level("x86-64-v4"),
    );
    // Name, its instruction; how many at x86-64, at v2, at v3, of them `ymm`.
    let rows = [
        ("words8", "pmaddwd", 1, 1, 1, 0),
        ("words16", "pmaddwd", 2, 2, 1, 1),
        ("words32", "pmaddwd", 4, 4, 2, 2),
        ("wordsk", "pmaddwd", 2, 2, 1, 1),
        ("bytes8", "pmaddubsw", 0, 0, 0, 0),
        ("bytes16", "pmaddubsw", 0, 1, 1, 0),
        ("bytes32", "pmaddubsw", 0, 2, 1, 1),
        ("bytes64", "pmaddubsw", 0, 4, 2, 2),
        ("bytesk", "pmaddubsw", 0, 2, 1, 1),
    ];
    for (name, op, sse2, sse, avx, ymm) in rows {
        let vop = format!("v{op}");
        let body = asm_body(&v3, name);
        assert_eq!(asm_count(&base, name, op, ""), sse2, "x86-64 `{name}`");
        assert_eq!(asm_count(&v2, name, op, ""), sse, "x86-64-v2 `{name}`");
        assert_eq!(
            asm_count(&v3, name, &vop, ""),
            avx,
            "x86-64-v3 `{name}`:\n{body}"
        );
        assert_eq!(
            asm_count(&v3, name, &vop, "ymm"),
            ymm,
            "x86-64-v3 `{name}`:\n{body}"
        );
    }
    for (name, op) in [("words32", "vpmaddwd"), ("bytes64", "vpmaddubsw")] {
        assert_eq!(asm_count(&v4, name, op, "zmm"), 1, "x86-64-v4 `{name}`");
    }
    for (name, op) in [
        ("words16", "vpmaddwd"),
        ("bytes32", "vpmaddubsw"),
        ("wordsk", "vpmaddwd"),
        ("bytesk", "vpmaddubsw"),
    ] {
        let body = asm_body(&v3, name);
        let ops: Vec<&str> = (body.lines())
            .filter_map(|l| l.split_whitespace().next())
            .filter(|op| !op.starts_with('.') && !op.ends_with(':') && !op.starts_with('#'))
            .collect();
        assert_eq!(ops, [op, "retq"], "x86-64-v3 `{name}`:\n{body}");
    }
    let generic = asm(Isa::default(), &["-march=x86-64-v3"]);
    for (name, op) in [("wordsk", "vpmaddwd"), ("bytesk", "vpmaddubsw")] {
        let body = asm_body(&generic, name);
        assert_eq!(
            asm_count(&generic, name, op, ""),
            0,
            "generic `{name}`:\n{body}"
        );
    }
}

/// Decisions 7454 and 7491: `lookup_probe.weir`'s 64-lane classifier of three lookups, called
/// from two loops (`count_bad`, `first_bad`, made external), is inlined into both at
/// x86-64-v3, neither holding a call, where the generic chain (`--emit-llvm`'s IR) leaves a
/// call of it in each; the probe prints its footer built so.
#[test]
fn lookup16_classifier_inlines_at_two_call_sites() {
    use super::common::Scratch;
    use super::{Bin, Device, file_analysis, typed};
    use weir::native::{self, BuildOpts, EmitOpts, Isa, OptLevel, Target};
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/lookup_probe.weir");
    let src = std::fs::read_to_string(&path).expect("read the probe");
    let an = file_analysis(&path, &src);
    let target = Target {
        cpu: Some("x86-64-v3"),
        features: &[],
    };
    let dir = Scratch::new("native-cliff");
    let calls = |isa: Isa| {
        let emit = EmitOpts {
            isa,
            ..EmitOpts::new(an.sources())
        };
        let ir = native::emit_llvm(&typed(&an), emit)
            .expect("inside the slice")
            .ir;
        let file = dir.join(format!("cliff{}.ll", isa.avx2));
        std::fs::write(&file, external(&ir, &["count_bad", "first_bad"])).expect("write the IR");
        let asm = clang_asm(&file, &["-march=x86-64-v3"]);
        ["count_bad", "first_bad"].map(|name| asm_count(&asm, name, "callq", ""))
    };
    let isa = native::target_isa(target).expect("clang's macros");
    assert_eq!(calls(isa), [0, 0], "a call left with `vpshufb`");
    assert!(
        calls(Isa::default()).iter().all(|&n| n > 0),
        "the generic chain is inlined"
    );
    let opts = BuildOpts {
        opt: OptLevel::O2,
        target,
        ..BuildOpts::O0
    };
    let out = Bin::of(&an, opts).run(Device::Sim, &[]);
    let got = String::from_utf8_lossy(&out.stdout);
    assert_eq!(got, "outcome: value 85003\ntrace: \n");
}

/// Decision 7424: `shr_proved(v, 4u8)` on a `Simd[32] u8`, the classifier's nibble shift, is a
/// shift by the amount's splat, which x86-64-v3 selects as one word shift by a scalar count and
/// a mask (there is no byte shift), with no call and no branch; AArch64 as one `ushr` per 16.
#[test]
fn vector_shift_by_scalar_is_one_shift() {
    use super::common::Scratch;
    use super::emit_ir;
    let ir = external(&emit_ir(include_str!("simd_shifts.w")), &["hi."]);
    let dir = Scratch::new("native-shift");
    let file = dir.join("shift.ll");
    std::fs::write(&file, &ir).expect("write the IR");
    let a64 = clang_asm(&file, &["--target=aarch64-linux-gnu"]);
    assert_eq!(asm_count(&a64, "hi", "ushr", ""), 2, "AArch64 `hi`");
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let v3 = clang_asm(&file, &["-march=x86-64-v3"]);
    let body = asm_body(&v3, "hi");
    assert_eq!(asm_count(&v3, "hi", "vpsrlw", "$4"), 1, "{body}");
    assert_eq!(asm_count(&v3, "hi", "vpand", ""), 1, "{body}");
    let ops = body.lines().filter_map(|l| l.split_whitespace().next());
    let jumps = ops
        .filter(|op| op.starts_with('j') || *op == "call")
        .count();
    assert_eq!(jumps, 0, "{body}");
}

/// `ir` with each function whose name starts with one of `fns` made external, so -O2 does not
/// inline it into `main` and it is measured whole.
fn external(ir: &str, fns: &[&str]) -> String {
    (ir.lines())
        .map(|l| {
            let probed = fns.iter().any(|f| l.contains(&format!("@w.fn_{f}")));
            let l = if probed {
                l.replacen("define internal ", "define ", 1)
            } else {
                l.to_string()
            };
            l + "\n"
        })
        .collect()
}

/// The IR file `file` as clang -O2 compiles it to assembly with `args`.
fn clang_asm(file: &std::path::Path, args: &[&str]) -> String {
    use super::common::{OutputWithin, TOOL_LIMIT};
    let out = std::process::Command::new(weir::native::clang())
        .args(["-O2", "-S", "-Wno-override-module", "-o", "-"])
        .args(args)
        .arg(file)
        .output_within(TOOL_LIMIT)
        .expect("run clang");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The assembly of function `name` in `asm`.
fn asm_body(asm: &str, name: &str) -> String {
    (asm.split("\n.Lfunc_end"))
        .find_map(|f| {
            f.split_once(&format!("\nw.fn_{name}."))
                .map(|(_, b)| b.to_string())
        })
        .unwrap_or_else(|| panic!("no `{name}` in:\n{asm}"))
}

/// The instructions of function `name` in `asm` with mnemonic `op` and operand text `with`.
fn asm_count(asm: &str, name: &str, op: &str, with: &str) -> usize {
    (asm_body(asm, name).lines())
        .filter(|l| l.split_whitespace().next() == Some(op) && l.contains(with))
        .count()
}

/// Decision 3873: a plain borrow's access claims its pointee's full alignment, so every storage
/// a borrow can name is aligned to its type. `align_borrows.w` puts a `Simd[64] u8` and a
/// `Simd[8] f32` in each (locals, fields, enum payloads, step frames and call areas, `par`
/// branches and the task frames they drive, handler state, an op result, boxes in the heap, an
/// arena, a pool and `Bytes` storage, `Gen`, `Rc`, `Ref`, raw slots and slices, a closure's
/// environment, drop glue's `self`), and beside them an `align(128)` `P` and an `align(4096)` `Q`
/// (decision 3877), also in a 4096-aligned local, an inline and a `byval` parameter, a `Mutex`,
/// a `with`'s exit slot, and the heap and arena frames of a recursive suspending function, and
/// reads it through `&`; `align_borrows_comm.w` resumes vector, `P` and `Q` op results into a
/// started `par` branch's copy of a shared frame's result field (`weir_rt_comm`). For both, the
/// differential matches the interpreter, and a build whose every load and store claiming more
/// than 8 first checks its address (`align_checked`) runs to the same outcome at -O0 and -O2, for
/// the host and `--target-cpu native`, sequential and threaded; the reads claim `align 64`,
/// `align 32`, `align 128` and `align 4096`.
#[test]
fn borrow_alignment_claims_hold() {
    use super::{Bin, Device, analysis, emit_ir, inside};
    use weir::native::{BuildOpts, OptLevel, Target};
    let cases = [
        (
            "align_borrows.w",
            include_str!("align_borrows.w"),
            "outcome: value -7760379703359220706\ntrace: \n",
        ),
        (
            "align_borrows_comm.w",
            include_str!("align_borrows_comm.w"),
            "outcome: value 657045564\ntrace: \n",
        ),
    ];
    super::common::par_map(&cases, |&(label, src, want)| {
        let ir = inside(label, &analysis(src)).ir;
        for (func, load) in [
            ("@w.fn_rd64.", "load <64 x i8>, ptr %t.0, align 64"),
            ("@w.fn_rd32.", "load <8 x float>, ptr %t.0, align 32"),
            ("@w.fn_rp.", "load %s.P, ptr %t.0, align 128"),
            ("@w.fn_rq.", "load %s.Q, ptr %t.0, align 4096"),
        ] {
            let body = (ir.split("\ndefine "))
                .find(|f| f.lines().next().is_some_and(|l| l.contains(func)))
                .unwrap_or_else(|| panic!("{label}: no {func} in the IR"));
            assert!(
                body.contains(load),
                "{label}: no `{load}` in {func}:\n{body}"
            );
        }
        let checked = align_checked(&emit_ir(src));
        assert!(
            checked.contains("call void @weir.misaligned"),
            "{label}: no access checked"
        );
        for opt in [OptLevel::O0, OptLevel::O2] {
            for cpu in [None, Some("native")] {
                let opts = BuildOpts {
                    opt,
                    target: Target { cpu, features: &[] },
                    ..BuildOpts::O0
                };
                let bin = Bin::compile(&checked, opts);
                for args in [&["--sequential-par"][..], &[]] {
                    let out = bin.run(Device::Sim, args);
                    assert_eq!(
                        String::from_utf8_lossy(&out.stdout),
                        want,
                        "{label} {opt:?} {cpu:?} {args:?}: {}",
                        out.status
                    );
                }
            }
        }
    });
}

/// `ir` with every non-atomic load and store that claims an alignment past 8 preceded by a call
/// of `@weir.misaligned`, which traps unless the address has that alignment: a run of the result
/// checks each claim it reaches. The check is not `willreturn`, so the optimiser cannot fold it
/// using the access's own claim.
fn align_checked(ir: &str) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(2 * ir.len());
    let mut n = 0usize;
    for line in ir.lines() {
        let t = line.trim_start();
        let access = (t.starts_with("store ") || t.contains(" = load ")) && !t.contains(" atomic ");
        if access
            && let Some((ptr, align)) = claim(t)
            && align > 8
        {
            let _ = writeln!(
                out,
                "  %ac.{n} = ptrtoint ptr {ptr} to i64\n  %ac.{n}.low = and i64 %ac.{n}, {}\n  %ac.{n}.bad = icmp ne i64 %ac.{n}.low, 0\n  call void @weir.misaligned(i1 %ac.{n}.bad)",
                align - 1
            );
            n += 1;
        }
        out.push_str(line);
        out.push('\n');
    }
    out.push_str(
        "define void @weir.misaligned(i1 %bad) noinline {\n  br i1 %bad, label %trap, label %ok\ntrap:\n  call void @llvm.trap()\n  unreachable\nok:\n  ret void\n}\n",
    );
    if !ir.contains("declare void @llvm.trap()") {
        out.push_str("declare void @llvm.trap()\n");
    }
    out
}

/// The pointer and alignment of a `load T, ptr P, align N` or `store T V, ptr P, align N`, when
/// `P` is a named value.
fn claim(access: &str) -> Option<(&str, usize)> {
    let (head, rest) = access.rsplit_once(", align ")?;
    let digits = rest.split(|c: char| !c.is_ascii_digit()).next()?;
    let ptr = head.rsplit_once(", ptr ")?.1;
    let named = (ptr.starts_with('%') || ptr.starts_with('@'))
        && !ptr.contains(|c: char| c.is_whitespace() || c == '(' || c == ',');
    let align = digits.parse().ok()?;
    named.then_some((ptr, align))
}
