//! CPU features as capabilities natively (systems.md §18.4): the runtime's detection masked by
//! `WEIR_CPU`, the `Cpu` queries and feature handlers' installation tests, `"target-features"`
//! on every instance given a feature capability (directly or through a handler instance's
//! Δ_inst), vectors crossing between instances compiled with different features, and the
//! folding a build for a target with the feature does.

use std::path::Path;
use std::process::{Command, Output};

use super::common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};
use super::{Bin, RtFlags, analysis, emit_ir, file_analysis, in_slice, typed};
use weir::interp::Limits;
use weir::native::{self, BuildOpts, EmitOpts, OptLevel, Target};
use weir::prelude::{CpuSet, Feature};

/// The features this host has, as `WEIR_CPU` names them (`none` for none): what the runtime's
/// `cpuid` and `xgetbv` detection finds, by `std`'s detection of the same instruction sets and
/// register state.
pub(super) fn host_names() -> String {
    let mut names: Vec<&str> = Vec::new();
    #[cfg(target_arch = "x86_64")]
    {
        use std::arch::is_x86_feature_detected as has;
        let sse42 = has!("ssse3") && has!("sse4.1") && has!("sse4.2");
        let avx2 = sse42 && has!("avx") && has!("avx2");
        let avx512 = avx2
            && has!("avx512f")
            && has!("avx512cd")
            && has!("avx512bw")
            && has!("avx512dq")
            && has!("avx512vl");
        let bmi2 = has!("bmi1") && has!("bmi2");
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
    }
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
        wide.contains("\"target-features\"=\"+sse4.2,+avx2\"")
            && wide.contains("ptr byval(<8 x i64>)"),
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
    let avx2 = "\"target-features\"=\"+sse4.2,+avx2\"";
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
            assert!(l.contains(avx2), "{l}");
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

/// The `define` lines of `ir`'s instances of `name`: (symbol, compiled with AVX2).
fn instances(ir: &str, name: &str) -> Vec<(String, bool)> {
    (ir.lines())
        .filter(|l| l.starts_with("define"))
        .filter_map(|l| {
            let at = l.find(&format!("@w.fn_{name}."))?;
            let sym = &l[at + 1..];
            let sym = &sym[..sym.find('(')?];
            Some((
                sym.to_string(),
                l.contains("\"target-features\"=\"+sse4.2,+avx2\""),
            ))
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
    let body = |sym: &str| -> String {
        let (_, rest) = (asm.split_once(&format!("\n{sym}:")))
            .unwrap_or_else(|| panic!("no `{sym}` in:\n{asm}"));
        rest.split(".Lfunc_end")
            .next()
            .unwrap_or_default()
            .to_string()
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
        // A host with AVX-512 is made to lack it.
        let lacks = host.has(Feature::Avx512).then_some("avx2");
        let (got, out) = run(&bin, lacks);
        let want = "outcome: halt \"the CPU lacks `Avx512`\"";
        assert_eq!(outcome(&got, &out), want, "{opts:?}");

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
