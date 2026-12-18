//! CPU features as capabilities natively (systems.md §18.4): the runtime's detection masked by
//! `WEIR_CPU`, the `Cpu` queries and feature handlers' installation tests, `"target-features"`
//! on every instance given a feature capability (directly or through a handler instance's
//! Δ_inst), vectors crossing between instances compiled with different features, and the
//! folding a build for a target with the feature does.

use std::path::Path;
use std::process::{Command, Output};

use super::common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};
use super::{Bin, RtFlags, analysis, emit_ir, emit_ir_for, file_analysis, in_slice, typed};
use weir::interp::Limits;
use weir::native::{self, BuildOpts, EmitOpts, Isa, OptLevel, Target};
use weir::prelude::{CpuSet, Feature, IsaLevel};

/// The `"target-features"` of an instance given an `Avx2` token on the x86-64 baseline: the
/// sets of x86-64-v3 but the bit manipulation (`Bmi2`'s), SSE4.2 and POPCNT included.
const AVX2: &str = "\"target-features\"=\"+sse4.2,+popcnt,+avx2,+fma,+f16c,+movbe\"";

/// XNU can enable ZMM on first use, after Rust's feature detector has read XCR0.
#[cfg(all(target_os = "macos", target_arch = "x86_64"))]
static MAC_AVX512: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| {
    let out = Command::new("/usr/sbin/sysctl")
        .args([
            "-n",
            "hw.optional.avx512f",
            "hw.optional.avx512cd",
            "hw.optional.avx512dq",
            "hw.optional.avx512bw",
            "hw.optional.avx512vl",
        ])
        .output()
        .expect("read Darwin CPU capabilities");
    assert!(out.status.success(), "{out:?}");
    String::from_utf8_lossy(&out.stdout)
        .split_ascii_whitespace()
        .eq(["1"; 5])
});

/// The host's features as `WEIR_CPU` names them, each feature its x86-64 level's whole set.
pub(super) fn host_names() -> String {
    #[cfg(not(target_arch = "x86_64"))]
    let names: Vec<&str> = Vec::new();
    #[cfg(target_arch = "x86_64")]
    let names = {
        use std::arch::is_x86_feature_detected as has;
        let mut names = Vec::new();
        let sse42 =
            has!("sse3") && has!("ssse3") && has!("sse4.1") && has!("sse4.2") && has!("popcnt");
        let avx2 =
            sse42 && has!("avx") && has!("avx2") && has!("fma") && has!("f16c") && has!("movbe");
        #[cfg(target_os = "macos")]
        let avx512 = avx2 && *MAC_AVX512;
        #[cfg(not(target_os = "macos"))]
        let avx512 = avx2
            && has!("avx512f")
            && has!("avx512cd")
            && has!("avx512bw")
            && has!("avx512dq")
            && has!("avx512vl");
        let bmi2 = has!("bmi1") && has!("bmi2") && has!("lzcnt");
        for (on, name) in [
            (sse42, "sse42"),
            (avx2, "avx2"),
            (bmi2, "bmi2"),
            (avx512, "avx512"),
        ] {
            if on {
                names.push(name);
            }
        }
        names
    };
    if names.is_empty() {
        "none".into()
    } else {
        names.join(",")
    }
}

/// The host's features as a set (`host_names`).
pub(super) fn host_set() -> CpuSet {
    CpuSet::parse(&host_names()).expect("the host's features parse")
}

/// The interpreter's limits answering the host's features, as a native run on it answers them:
/// the differential pins both sides to the host's set (systems.md §18.4).
pub(super) fn host_limits() -> Limits {
    Limits {
        cpu: host_set(),
        ..Limits::default()
    }
}

const O2: BuildOpts = BuildOpts {
    opt: OptLevel::O2,
    ..BuildOpts::O0
};

/// `bin` run on the simulated device with `--report`, `WEIR_CPU` set to `cpu` (unset for
/// `None`): its stdout, and the output whole.
fn run(bin: &Bin, cpu: Option<&str>) -> (String, Output) {
    let mut c = Command::new(&bin.path);
    c.env("WEIR_DEVICE", "sim")
        .env_remove("WEIR_CPU")
        .rt(&["--report"]);
    if let Some(set) = cpu {
        c.env("WEIR_CPU", set);
    }
    let out = c.output_within(RUN_LIMIT).expect("run");
    (String::from_utf8_lossy(&out.stdout).into_owned(), out)
}

/// `got`'s first line, and its exit status the one its outcome names (`native::report_status`).
fn outcome(got: &str, out: &Output) -> String {
    assert_eq!(out.status.code(), native::report_status(got), "{got}");
    got.lines().next().unwrap_or_default().to_string()
}

/// Vectors of 64 and 32 bytes cross by value into and out of an AVX2 instance from baseline code
/// (a closure, compiled without the feature) and from it into a baseline function, matching the
/// interpreter at -O0 and -O2: LLVM passes such a vector in the registers each function's own
/// features choose (rust-lang/rust#116558), so where a program has an instance compiled with a
/// feature its target lacks every vector argument and result crosses in memory.
#[test]
fn vectors_cross_feature_boundaries() {
    let inside = in_slice("cpu_abi.w", include_str!("cpu_abi.w"));
    let wide = (inside.ir.lines())
        .find(|l| l.starts_with("define") && l.contains("@w.fn_wide."))
        .expect("`wide` is defined");
    assert!(
        wide.contains(AVX2) && wide.contains("ptr byval(<8 x i64>)"),
        "{wide}"
    );
}

/// `cpu_pass.w` matches the interpreter, and its IR shows what crosses a Weir call in memory
/// once an instance is compiled with AVX2: a struct holding a vector, one aligned past 8 and an
/// enum whose payload is a vector, and no struct or enum aligned to 8 or less. Instances given
/// overlapping tokens (`Avx2` and `Sse42`, directly or through `Both`'s Δ_inst) have both
/// features, and a `with` body adding none to its installer's (`HasSse42` inside an AVX2
/// instance) is inlined, while one adding some (`HasAvx2` in `main`) is a call.
#[test]
fn vectors_and_only_vectors_cross_in_memory() {
    let ir = in_slice("cpu_pass.w", include_str!("cpu_pass.w")).ir;
    let defines = |name: &str| -> Vec<&str> {
        let at = format!("@w.{name}.");
        let found: Vec<&str> = (ir.lines())
            .filter(|l| l.starts_with("define") && l.contains(&at))
            .collect();
        assert!(!found.is_empty(), "no `{name}` in:\n{ir}");
        found
    };
    let wide = defines("fn_wide")[0];
    for (ty, mem) in [
        ("V", true),
        ("A", true),
        ("E", true),
        ("P", false),
        ("B", false),
        ("F", false),
        ("G", false),
    ] {
        let crossing = if mem {
            format!("ptr byval(%s.{ty})")
        } else {
            format!("%s.{ty} %arg.")
        };
        assert!(
            wide.contains(&crossing),
            "`{ty}` crossing as `{crossing}`: {wide}"
        );
    }
    for name in [
        "fn_wide",
        "fn_two",
        "fn_run",
        "cl_Both_below",
        "fn_again",
        "with_body_HasSse42",
        "with_body_HasAvx2",
    ] {
        for l in defines(name) {
            assert!(l.contains(AVX2), "{l}");
        }
    }
    for l in defines("with_body_HasSse42") {
        assert!(l.ends_with(" alwaysinline {"), "{l}");
    }
    for l in defines("with_body_HasAvx2") {
        assert!(!l.contains("alwaysinline"), "{l}");
    }
}

/// An instance compiled with a CPU feature chooses its instructions as for a target with it
/// (`Isa::with_cpu_features`): in `tests/std/utf8_lookup.weir`'s IR for the x86-64 baseline,
/// `std::utf8`'s `Avx2Lookup` clauses shuffle with AVX2's `vpshufb` (a 16-lane lookup with
/// SSSE3's), `Sse42Lookup`'s with SSSE3's `pshufb` only, and `PlainLookup`'s with neither; in
/// `cpu_isa.w`'s (which matches the interpreter), an `Avx512` instance's 64-lane lookup is
/// AVX-512BW's, an `Avx2` one's 32-byte multiply-add AVX2's and an `Sse42` one's `mask_all` the
/// whole-vector test SSE4.1's `ptest` is selected from, each where the baseline's is generic.
#[test]
fn a_feature_instance_chooses_its_instructions() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/utf8_lookup.weir");
    let src = std::fs::read_to_string(&path).expect("read the program");
    let an = file_analysis(&path, &src);
    let ir = native::emit_llvm(&typed(&an), EmitOpts::new(an.sources()))
        .expect("inside the slice")
        .ir;
    let (avx2, ssse3) = ("@llvm.x86.avx2.pshuf.b(", "@llvm.x86.ssse3.pshuf.b.128(");
    // The bodies of `handler`'s clause instances, each from its `define` to the next.
    let clauses = |handler: &str| -> Vec<&str> {
        let at = format!("@w.cl_{handler}");
        let found: Vec<&str> = (ir.split("\ndefine ").skip(1))
            .filter(|f| f.lines().next().is_some_and(|l| l.contains(&at)))
            .collect();
        assert_eq!(found.len(), 3, "`{handler}`'s three clauses in:\n{ir}");
        found
    };
    let wide = clauses("Avx2Lookup");
    assert!(wide.iter().all(|f| f.contains(avx2) || f.contains(ssse3)));
    assert_eq!(wide.iter().filter(|f| f.contains(avx2)).count(), 2);
    for f in clauses("Sse42Lookup") {
        assert!(f.contains(ssse3) && !f.contains(avx2), "{f}");
    }
    for f in clauses("PlainLookup") {
        assert!(!f.contains("pshuf"), "{f}");
    }
    let ir = in_slice("cpu_isa.w", include_str!("cpu_isa.w")).ir;
    let body = |name: &str| -> &str {
        let at = format!("@w.fn_{name}.");
        (ir.split("\ndefine ").skip(1))
            .find(|f| f.lines().next().is_some_and(|l| l.contains(&at)))
            .unwrap_or_else(|| panic!("no `{name}` in:\n{ir}"))
    };
    for (name, chosen) in [
        ("shuf", "@llvm.x86.avx512.pshuf.b.512("),
        ("madd", "@llvm.x86.avx2.pmadd.ub.sw("),
        ("same", " to i128\n"),
    ] {
        let (plain, wide) = (body(name), body(&format!("{name}_wide")));
        assert!(wide.contains(chosen), "`{chosen}` in:\n{wide}");
        assert!(!plain.contains(chosen), "`{chosen}` in:\n{plain}");
    }
}

/// Codegen visits even the x86-only arms of the dispatch before optimization removes them.
#[test]
fn apple_silicon_accepts_every_dispatch_arm() {
    let dir = Scratch::new("arm64-dispatch");
    let ir = emit_ir_for(
        include_str!("cpu_isa.w"),
        Isa {
            neon: true,
            ..Isa::default()
        },
    );
    let path = dir.join("dispatch.ll");
    std::fs::write(&path, ir).unwrap();
    let out = Command::new(native::clang())
        .args([
            "--target=arm64-apple-macos13",
            "-Wno-override-module",
            "-O0",
        ])
        .arg("-S")
        .arg(path)
        .args(["-o", "-"])
        .output_within(TOOL_LIMIT)
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{diagnostic}");
    assert!(
        !diagnostic.contains("not a recognized feature"),
        "{diagnostic}"
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("tbl.16b\t"));
}

/// An instance compiled with `Avx512` folds a `Cpu` query of it to `true`
/// (`Isa::with_cpu_features`, then `Isa::cpu_features`): on the x86-64 baseline, `q`'s
/// `cpu.avx512()` reads no runtime word, while `main`'s, compiled without it, does.
#[test]
fn an_avx512_instance_folds_its_own_query() {
    let ir = emit_ir(
        "fn q[w: Avx512, cpu: Cpu]() -> Bool { cpu.avx512() }\n\
         fn main[cpu: Cpu]() -> Int {\n\
         if cpu.avx512() { with w = HasAvx512[cpu]() { if q[w, cpu]() { 1 } else { 2 } } } else { 0 }\n\
         }\n",
    );
    let body = |name: &str| -> &str {
        let at = format!("@w.fn_{name}.");
        (ir.split("\ndefine ").skip(1))
            .find(|f| f.lines().next().is_some_and(|l| l.contains(&at)))
            .unwrap_or_else(|| panic!("no `{name}` in:\n{ir}"))
    };
    assert!(!body("q").contains("@weir_rt_cpu"), "{ir}");
    assert!(body("main").contains("@weir_rt_cpu"), "{ir}");
}

/// The `define` lines of `ir`'s instances of `name`: (symbol, compiled with AVX2).
fn instances(ir: &str, name: &str) -> Vec<(String, bool)> {
    (ir.lines())
        .filter(|l| l.starts_with("define"))
        .filter_map(|l| {
            let at = l.find(&format!("@w.fn_{name}."))?;
            let sym = &l[at + 1..];
            let sym = &sym[..sym.find('(')?];
            Some((sym.to_string(), l.contains(AVX2)))
        })
        .collect()
}

/// systems.md §18.4 "An instance holds what its capabilities hold": `run` is given a `Wide`
/// instance holding an `Avx2` token in one branch and `Narrow` in the other, so it has two
/// instances, one compiled with AVX2 (`--emit-llvm` shows its `"target-features"`); measured
/// whole (made external, so -O2 inlines neither into `main`), the AVX2 one compares the four
/// lanes with one `ymm` `vpcmpgtq` and the baseline one uses no `ymm` register.
#[test]
fn an_instance_holds_what_its_capabilities_hold() {
    let src = include_str!("cpu_dispatch.w");
    let ir = emit_ir(src);
    let runs = instances(&ir, "run");
    assert_eq!(runs.len(), 2, "two instances of `run`:\n{ir}");
    let (wide, narrow) = match (&runs[0], &runs[1]) {
        ((w, true), (n, false)) | ((n, false), (w, true)) => (w.clone(), n.clone()),
        _ => panic!("one `run` with AVX2 and one without: {runs:?}"),
    };
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let ir: String = (ir.lines())
        .map(|l| {
            let probed = l.starts_with("define internal ")
                && (l.contains(&format!("@{wide}(")) || l.contains(&format!("@{narrow}(")));
            let l = if probed {
                l.replacen("define internal ", "define ", 1)
            } else {
                l.to_string()
            };
            l + "\n"
        })
        .collect();
    let dir = Scratch::new("native-cpu");
    let file = dir.join("dispatch.ll");
    std::fs::write(&file, &ir).expect("write the IR");
    let out = Command::new(native::clang())
        .args(["-O2", "-S", "-Wno-override-module", "-o", "-"])
        .arg(&file)
        .output_within(TOOL_LIMIT)
        .expect("run clang");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let asm = String::from_utf8_lossy(&out.stdout);
    let body = |sym: &str| {
        // Mach-O prefixes C symbols with `_` and need not emit ELF's `.Lfunc_end`.
        let (_, rest) = asm
            .split_once(&format!("\n{sym}:"))
            .or_else(|| asm.split_once(&format!("\n_{sym}:")))
            .unwrap_or_else(|| panic!("no `{sym}` in:\n{asm}"));
        rest.split_once("-- End function")
            .unwrap_or_else(|| panic!("no end of `{sym}` in:\n{asm}"))
            .0
    };
    let (wide, narrow) = (body(&wide), body(&narrow));
    assert!(
        (wide.lines()).any(|l| l.trim_start().starts_with("vpcmpgtq") && l.contains("ymm")),
        "no `ymm` `vpcmpgtq` in the AVX2 instance:\n{wide}"
    );
    assert!(
        !narrow.contains("ymm"),
        "a `ymm` register in the baseline instance:\n{narrow}"
    );
}

/// `cpu_dispatch.w` and the installations natively on this host: the default run takes the AVX2
/// branch where the host has AVX2, `WEIR_CPU=none` the fallback, to the same count; installing
/// `HasAvx512` on a CPU without it, or `HasAvx2` under `WEIR_CPU=sse42`, halts with the
/// interpreter's line and status; a `WEIR_CPU` naming no feature is refused before the program
/// starts, with the interpreter's message and status 2. Built for `x86-64-v3`, a query of AVX2
/// is `true` and its installation tests nothing: the binary requires AVX2 anyway, so it takes
/// that branch and installs `HasAvx2` under `WEIR_CPU=none` too.
#[test]
fn dispatch_runs_both_branches() {
    let host = host_set();
    let dispatch = analysis(include_str!("cpu_dispatch.w"));
    let avx2 = analysis("fn main[cpu: Cpu]() -> Int { with t = HasAvx2[cpu]() { 1 } }\n");
    let avx512 = analysis("fn main[cpu: Cpu]() -> Int { with t = HasAvx512[cpu]() { 1 } }\n");
    for opts in [BuildOpts::O0, O2] {
        let bin = Bin::of(&dispatch, opts);
        let (got, out) = run(&bin, None);
        let want = if host.has(Feature::Avx2) { 21 } else { 20 };
        assert_eq!(
            outcome(&got, &out),
            format!("outcome: value {want}"),
            "{opts:?}"
        );
        let (got, out) = run(&bin, Some("none"));
        assert_eq!(outcome(&got, &out), "outcome: value 20", "{opts:?}");

        let bin = Bin::of(&avx512, opts);
        let (got, out) = run(&bin, None);
        let lacks = "outcome: halt \"the CPU lacks `Avx512`\"";
        if host.has(Feature::Avx512) {
            assert_eq!(outcome(&got, &out), "outcome: value 1", "{opts:?}");
            let (got, out) = run(&bin, Some("avx2"));
            assert_eq!(outcome(&got, &out), lacks, "{opts:?}");
        } else {
            assert_eq!(outcome(&got, &out), lacks, "{opts:?}");
        }

        let bin = Bin::of(&avx2, opts);
        let (got, out) = run(&bin, Some("sse42"));
        let want = "outcome: halt \"the CPU lacks `Avx2`\"";
        assert_eq!(outcome(&got, &out), want, "{opts:?}");
        if host.has(Feature::Avx2) {
            let (got, out) = run(&bin, None);
            assert_eq!(outcome(&got, &out), "outcome: value 1", "{opts:?}");
        }
        let (_, out) = run(&bin, Some("avx2, avx3"));
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{err}");
        assert!(
            err.contains("`WEIR_CPU` names `avx3`, which is no feature"),
            "{err}"
        );
    }
    if !(cfg!(target_arch = "x86_64") && host.has(Feature::Avx2) && host.has(Feature::Bmi2)) {
        return;
    }
    let v3 = BuildOpts {
        target: Target {
            cpu: Some("x86-64-v3"),
            features: &[],
        },
        ..O2
    };
    let (got, out) = run(&Bin::of(&dispatch, v3), Some("none"));
    assert_eq!(outcome(&got, &out), "outcome: value 21");
    let (got, out) = run(&Bin::of(&avx2, v3), Some("none"));
    assert_eq!(outcome(&got, &out), "outcome: value 1");
}

/// systems.md §18.4 "Dispatch without a `Cpu`": `cpu_widest.w`'s `count` installs `Widest`
/// with an empty row, so `below`, which takes `Isa`, has an instance compiled for x86-64-v3, one
/// for x86-64-v2 and one for the build's baseline. The installation asks the runtime's word for
/// AVX2 and BMI2 (x86-64-v3) and for SSE4.2 (x86-64-v2), and nothing else: one load and test a
/// feature. The run matches the interpreter, and gives its value with each level forced by
/// `WEIR_CPU` at -O0 and -O2. For a target at x86-64-v3 the tests fold, and no load is left.
#[test]
fn widest_has_an_instance_per_level() {
    let src = include_str!("cpu_widest.w");
    let ir = in_slice("cpu_widest.w", src).ir;
    let mut levels: Vec<&str> = (ir.lines())
        .filter(|l| l.starts_with("define") && l.contains("@w.fn_below."))
        .map(|l| match l.split_once("\"target-features\"=\"") {
            Some((_, fs)) => &fs[..fs.find('"').unwrap_or(fs.len())],
            None => "",
        })
        .collect();
    levels.sort_unstable();
    let v3 = "+sse4.2,+popcnt,+avx2,+fma,+f16c,+movbe,+bmi,+bmi2,+lzcnt";
    assert_eq!(levels, ["", "+sse4.2,+popcnt", v3], "{ir}");
    // The masks of the runtime's word `count` tests: `Feature::bit`s.
    let masks = |ir: &str| -> Vec<String> {
        let count = (ir.split("\ndefine "))
            .find(|f| f.contains("@w.fn_count."))
            .unwrap_or_else(|| panic!("no `count` in:\n{ir}"));
        let loads: Vec<&str> = (count.lines())
            .filter_map(|l| l.split_once(" = load i64, ptr @weir_rt_cpu"))
            .map(|(t, _)| t.trim())
            .collect();
        (loads.iter())
            .filter_map(|t| {
                let and = format!(" = and i64 {t}, ");
                let l = count.lines().find(|l| l.contains(&and))?;
                Some(l.rsplit(' ').next()?.to_string())
            })
            .collect::<Vec<_>>()
    };
    let bit = |f: Feature| f.bit().to_string();
    let mut tested = masks(&ir);
    tested.sort_unstable();
    let want = [bit(Feature::Sse42), bit(Feature::Avx2), bit(Feature::Bmi2)];
    assert_eq!(tested, want, "{ir}");
    let v3_isa = Isa {
        sse2: true,
        ssse3: true,
        sse41: true,
        sse42: true,
        avx2: true,
        fma: true,
        bmi2: true,
        ..Isa::default()
    };
    assert!(masks(&emit_ir_for(src, v3_isa)).is_empty());
    let widest = analysis(src);
    for opts in [BuildOpts::O0, O2] {
        let bin = Bin::of(&widest, opts);
        let forced = ["none", "sse42", "sse42,bmi2", "avx2", "avx2,bmi2"];
        for cpu in forced.into_iter().map(Some).chain([None]) {
            let (got, out) = run(&bin, cpu);
            assert_eq!(outcome(&got, &out), "outcome: value 24", "{opts:?} {cpu:?}");
        }
    }
}

/// Decision 14185: `Isa.level()` under `Widest` answers the level of the arm it runs under, a
/// constant of each instance (no instance of `rank` reads the runtime's word), matching the
/// interpreter on the host's set; with each set forced by `WEIR_CPU`, at -O0 and -O2, the
/// level of what the set and the host have in common among `Widest`'s levels. Built for
/// x86-64-v3 it is 3 under every set: the binary requires the level, so its arms' tests fold
/// and the level is that of the target's features with the arm's.
#[test]
fn isa_level_is_each_instances_own() {
    let src = include_str!("cpu_level.w");
    let ir = in_slice("cpu_level.w", src).ir;
    let ranks: Vec<&str> = (ir.split("\ndefine "))
        .filter(|f| {
            f.split('(')
                .next()
                .is_some_and(|h| h.contains("@w.fn_rank."))
        })
        .collect();
    assert_eq!(ranks.len(), 3, "an instance per arm: {ir}");
    assert!(ranks.iter().all(|f| !f.contains("@weir_rt_cpu")), "{ir}");
    let (an, host) = (analysis(src), host_set());
    for opts in [BuildOpts::O0, O2] {
        let bin = Bin::of(&an, opts);
        for cpu in ["none", "sse42", "sse42,bmi2", "avx2", "avx2,bmi2"] {
            let set = CpuSet::parse(cpu).expect("a set");
            let level = IsaLevel::of(|f| f != Feature::Avx512 && set.has(f) && host.has(f));
            let want = [0, 2, 3, 4][level as usize];
            let (got, out) = run(&bin, Some(cpu));
            let line = format!("outcome: value {want}");
            assert_eq!(outcome(&got, &out), line, "{opts:?} {cpu}");
        }
    }
    let v3 = BuildOpts {
        target: Target {
            cpu: Some("x86-64-v3"),
            features: &[],
        },
        ..O2
    };
    let bin = Bin::of(&an, v3);
    for cpu in ["none", "sse42", "avx2,bmi2"] {
        let (got, out) = run(&bin, Some(cpu));
        assert_eq!(outcome(&got, &out), "outcome: value 3", "x86-64-v3 {cpu}");
    }
}

/// systems.md §18.4 "Dispatch without a `Cpu`": `cpu_widest_nested.w`'s `mid` holds `Isa` and
/// installs `Widest` again. At -O2 an installer is `noinline` (a caller would take the baseline's
/// arm whole); an arm's `with` body keeps its installer's features, never the level it proves;
/// and an instance compiled for a level folds the tests of what the level has
/// (`Isa::with_cpu_features`): x86-64-v3's `mid` tests nothing, x86-64-v2's AVX2 and BMI2, the
/// baseline's all three.
#[test]
fn widest_folds_what_its_level_holds() {
    let an = analysis(include_str!("cpu_widest_nested.w"));
    let emit = EmitOpts {
        opt: OptLevel::O2,
        ..EmitOpts::new(an.sources())
    };
    let ir = (native::emit_llvm(&typed(&an), emit).expect("inside the slice")).ir;
    let features = |head: &str| match head.split_once("\"target-features\"=\"") {
        Some((_, fs)) => fs[..fs.find('"').unwrap_or(fs.len())].to_string(),
        None => String::new(),
    };
    // Each function named `name…`: its `define` line and its body.
    let defines = |name: &str| -> Vec<(&str, &str)> {
        (ir.split("\ndefine ").skip(1))
            .filter_map(|f| Some((f.lines().next()?, f)))
            .filter(|(head, _)| head.contains(name))
            .collect()
    };
    let (v2, v3) = (
        "+sse4.2,+popcnt",
        "+sse4.2,+popcnt,+avx2,+fma,+f16c,+movbe,+bmi,+bmi2,+lzcnt",
    );
    // The masks of the runtime's word each instance of `mid` tests (`Feature::bit`s), by level.
    let mut tested: Vec<(String, Vec<u8>)> = (defines("@w.fn_mid.").into_iter())
        .map(|(head, f)| {
            assert!(
                head.contains(" noinline"),
                "an installer not `noinline`: {head}"
            );
            let mut masks: Vec<u8> = (f.lines())
                .filter_map(|l| l.split_once(" = load i64, ptr @weir_rt_cpu"))
                .filter_map(|(t, _)| {
                    let and = format!(" = and i64 {}, ", t.trim());
                    f.lines()
                        .find(|l| l.contains(&and))?
                        .rsplit(' ')
                        .next()?
                        .parse()
                        .ok()
                })
                .collect();
            masks.sort_unstable();
            (features(head), masks)
        })
        .collect();
    tested.sort();
    let (sse42, avx2, bmi2) = (
        Feature::Sse42.bit(),
        Feature::Avx2.bit(),
        Feature::Bmi2.bit(),
    );
    let mut all = vec![sse42, avx2, bmi2];
    let mut wide = vec![avx2, bmi2];
    all.sort_unstable();
    wide.sort_unstable();
    let want = vec![
        (String::new(), all),
        (v2.to_string(), wide),
        (v3.to_string(), vec![]),
    ];
    assert_eq!(tested, want, "{ir}");
    // `main`'s three bodies and the baseline `mid`'s with no features, v2's `mid`'s at v2,
    // v3's at v3.
    let mut bodies: Vec<String> = (defines("@w.with_body_Widest.").into_iter())
        .map(|(head, _)| features(head))
        .collect();
    bodies.sort();
    let mut want: Vec<String> = [""; 6]
        .into_iter()
        .chain([v2; 3])
        .chain([v3; 3])
        .map(String::from)
        .collect();
    want.sort();
    assert_eq!(bodies, want, "{ir}");
    for (head, _) in defines("@w.fn_main.") {
        assert!(
            head.contains(" noinline"),
            "an installer not `noinline`: {head}"
        );
    }
}

/// Decision 14165: `simd_lookup16` under each level `Widest` installs (`cpu_lookup.w`: 16, 32
/// and 64 lanes, one table and one per 16 lanes, all 256 index bytes, generated tables) gives
/// every lane the built-in's answer, checked in the program against the table read lane by
/// lane, matching the interpreter; and the same value with the baseline (the select tree) and
/// x86-64-v2 (`pshufb`) forced by `WEIR_CPU`, at -O0 and -O2.
#[test]
fn lookup16_at_every_level() {
    let src = include_str!("cpu_lookup.w");
    in_slice("cpu_lookup.w", src);
    let an = analysis(src);
    for opts in [BuildOpts::O0, O2] {
        let bin = Bin::of(&an, opts);
        let (got, out) = run(&bin, None);
        let want = outcome(&got, &out);
        assert_ne!(want, "outcome: value -1", "{opts:?}: a lane differs");
        for cpu in ["none", "sse42"] {
            let (got, out) = run(&bin, Some(cpu));
            assert_eq!(outcome(&got, &out), want, "{opts:?} {cpu}");
        }
    }
}
