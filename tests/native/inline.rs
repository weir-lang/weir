//! Inline hints natively (`#[inline]`, `#[inline(always)]`, `#[inline(never)]`; docs/syntax.md):
//! a call LLVM keeps across a CPU-feature difference stays correct and `--remarks` lists it,
//! the `always` budget keeps a doubling chain of `always` helpers from clang's cliff, and no hint
//! changes what a tests/std program prints. The IR pins of each hint's place are tests/cli.rs's
//! `build_honours_inline_hints`.

use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use super::common::{self, OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};
use super::cpu::{host_names, host_set};
use super::{RtFlags, covered, file_analysis, typed};
use weir::native::{self, BuildOpts, EmitOpts, HintAll, OptLevel};
use weir::prelude::Feature;
use weir::syntax::InlineHint;

/// `weir` on `args` in `dir`, `WEIR_CPU` set to `cpu` when given: the exit code, stdout and
/// stderr.
fn weir(dir: &Path, args: &[&str], cpu: Option<&str>) -> (Option<i32>, String, String) {
    let mut c = Command::new(env!("CARGO_BIN_EXE_weir"));
    c.current_dir(dir).env_remove("WEIR_CPU").args(args);
    if let Some(set) = cpu {
        c.env("WEIR_CPU", set);
    }
    let out = c.output_within(TOOL_LIMIT).expect("weir");
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    (out.status.code(), text(&out.stdout), text(&out.stderr))
}

/// The binary `bin` on the simulated device with `--report`, `WEIR_CPU` set to `cpu`: its stdout.
fn run_bin(bin: &Path, cpu: &str) -> String {
    let out = Command::new(bin)
        .env("WEIR_DEVICE", "sim")
        .env("WEIR_CPU", cpu)
        .rt(&["--report"])
        .output_within(RUN_LIMIT)
        .expect("run");
    let got = String::from_utf8_lossy(&out.stdout).into_owned();
    assert_eq!(out.status.code(), native::report_status(&got), "{got}");
    got
}

/// An `#[inline(always)]` function compiled with AVX2 (`wide`, given an `Avx2` token) called from
/// a closure compiled without it stays a call (LLVM 23.1 keeps an `alwaysinline` call whose
/// callee has features its caller lacks, LLVM 7bdca28): the build succeeds, `--remarks` lists
/// that call at its Weir line, and the binary prints what `weir run` prints under
/// `WEIR_CPU=none` (the fallback) and `all` (the AVX2 branch where the host has it).
///
/// The kept call is correct, not only kept, for two reasons, both pinned by
/// `a_kept_call_rests_on_two_facts`: a vector crosses a Weir call between instances of
/// different features in memory (`abi_pass`, decision 9465), which holds at `-O2` because LLVM
/// runs no argument promotion there to turn the pointer back into a vector in registers; and
/// LLVM 23.1 also refuses to inline a function whose nested calls would cross features with a
/// different vector ABI (LLVM 37b8e76), which would hold without the first.
#[test]
fn a_kept_always_call_across_features_runs_as_interpreted() {
    let dir = Scratch::new("inline-kept");
    let src = include_str!("cpu_abi.w").replace("fn wide[", "#[inline(always)]\nfn wide[");
    std::fs::write(dir.join("kept.w"), &src).expect("write the program");
    let line = 1
        + (src.lines())
            .position(|l| l.contains("let f = |x"))
            .expect("the closure");
    let (code, _, err) = weir(
        dir.path(),
        &["build", "-O", "--remarks", "-o", "kept", "kept.w"],
        None,
    );
    assert_eq!(code, Some(0), "{err}");
    let want = format!(
        "kept.w:{line}:55: remark: `wide` is #[inline(always)] and is not inlined (conflicting target features)\n"
    );
    assert!(err.contains(&want), "want {want}in:\n{err}");
    assert!(!err.contains("note:"), "{err}");
    for cpu in ["none", "all"] {
        let got = run_bin(&dir.join("kept"), cpu);
        let (code, interp, err) = weir(dir.path(), &["run", "kept.w"], Some(cpu));
        assert_eq!(code, Some(0), "{err}");
        assert_eq!(got.lines().next(), interp.lines().next(), "WEIR_CPU={cpu}");
    }
}

/// The review's `ll/abi3.ll` (round r14255, P3-6): a baseline `f` takes a vector by pointer and
/// is `noinline`; `g`, `alwaysinline`, calls it; `h`, compiled with AVX2, calls `g`. At `-O2` no
/// argument promotion runs, so `f`'s pointer stays a pointer and `g` is inlined into `h`; at
/// `-O3` argument promotion makes `f` take the vector in registers, and LLVM 23.1 then keeps
/// `g` a call in `h` (`conflicting target features`, the nested call's ABI checked, LLVM
/// 37b8e76). Both binaries print the vector whole. A move of `weir build -O` to `-O3` would rest
/// on the second fact alone.
#[test]
fn a_kept_call_rests_on_two_facts() {
    const ABI3: &str = r#"target triple = "x86_64-unknown-linux-gnu"
@fmt = private constant [4 x i8] c"%d \00"
@nl = private constant [2 x i8] c"\0A\00"
declare i32 @printf(ptr, ...)
define internal void @f(ptr noalias readonly align 32 dereferenceable(32) %x) noinline {
  %v = load <8 x i32>, ptr %x, align 32
  br label %loop
loop:
  %i = phi i32 [0, %0], [%n, %loop]
  %e = extractelement <8 x i32> %v, i32 %i
  call i32 (ptr, ...) @printf(ptr @fmt, i32 %e)
  %n = add i32 %i, 1
  %d = icmp eq i32 %n, 8
  br i1 %d, label %out, label %loop
out:
  call i32 (ptr, ...) @printf(ptr @nl)
  ret void
}
define internal void @g(ptr align 32 dereferenceable(32) %x, i1 %y) alwaysinline {
  br i1 %y, label %a, label %b
a:
  call void @g(ptr %x, i1 %y)
  ret void
b:
  call void @f(ptr %x)
  ret void
}
define internal void @h(ptr align 32 dereferenceable(32) %x, i1 %y) noinline "target-features"="+avx,+avx2" {
  call void @g(ptr %x, i1 %y)
  ret void
}
@vals = global <8 x i32> <i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 8>
@flag = global i1 false
define i32 @main() {
  %y = load volatile i1, ptr @flag
  %v = load volatile <8 x i32>, ptr @vals
  %p = alloca <8 x i32>, align 32
  store <8 x i32> %v, ptr %p, align 32
  call void @h(ptr %p, i1 %y)
  ret i32 0
}
"#;
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let dir = Scratch::new("inline-abi3");
    let ll = dir.join("abi3.ll");
    std::fs::write(&ll, ABI3).expect("write the IR");
    let clang = native::clang();
    let kept = "remark: <unknown>:0:0: 'g' not inlined into 'h' because it should never be inlined (cost=never): conflicting target features";
    for (opt, promotes) in [("-O2", false), ("-O3", true)] {
        let passes = Command::new(&clang)
            .args([
                opt,
                "-c",
                "-o",
                "/dev/null",
                "-mllvm",
                "-print-pipeline-passes",
            ])
            .arg(&ll)
            .output_within(TOOL_LIMIT)
            .expect("clang");
        let passes = String::from_utf8_lossy(&passes.stdout);
        assert_eq!(passes.contains("argpromotion"), promotes, "{opt}: {passes}");
        let bin = dir.join(format!("abi3{opt}"));
        let out = Command::new(&clang)
            .args([opt, "-Wno-override-module", "-Rpass-missed=inline", "-o"])
            .arg(&bin)
            .arg(&ll)
            .output_within(TOOL_LIMIT)
            .expect("clang");
        let remarks = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{opt}: {remarks}");
        assert_eq!(remarks.contains(kept), promotes, "{opt}:\n{remarks}");
        if host_set().has(Feature::Avx2) {
            let run = Command::new(&bin).output_within(RUN_LIMIT).expect("run");
            assert_eq!(String::from_utf8_lossy(&run.stdout), "1 2 3 4 5 6 7 8 \n");
        }
    }
}

/// The review's generator (`cliff/gen.py`, P1-1) as Core W at depth `depth`: `h_i` calls
/// `h_{i+1}` at two sites, each `h` marked `hint` when given, and `main` calls `h0` a thousand
/// times.
fn doubling_chain(depth: usize, hint: Option<&str>) -> String {
    let attr = hint.map(|h| format!("{h}\n")).unwrap_or_default();
    let mut s = String::new();
    for i in 0..depth {
        s += &attr;
        if i + 1 == depth {
            s += &format!(
                "fn h{i}(x: u64) -> u64 {{\n    let a = x *% 11400714819323198485u64;\n    a = bit_xor(a, shr_proved(a, 29u32));\n    if bit_and(a, 1u64) == 0u64 {{ a +% 17u64 }} else {{ a *% 3u64 }}\n}}\n"
            );
        } else {
            let (j, k, m) = (i + 1, i + 1, 2 * i + 5);
            s += &format!(
                "fn h{i}(x: u64) -> u64 {{\n    let a = h{j}(x +% {k}u64);\n    let b = h{j}(bit_xor(a, {m}u64));\n    if b > a {{ b -% a }} else {{ a +% b }}\n}}\n"
            );
        }
    }
    s + "fn main() -> Int {\n    let s: u64 = 0u64;\n    for i in 0..1000 { s = s +% h0(wrap<Int, u64>(i)) };\n    wrap<u64, Int>(rem_proved(s, 1000u64))\n}\n"
}

/// The review's ring (round r14255, `c/mut.py`): `r` functions `m0`…, each calling the next
/// (the last `m0`) at `k` sites after `lines` mixing lines, each marked `hint` when given, and
/// `main` summing `m0(i, 8)` over ten `i`; `n` counts down so the recursion ends.
fn ring(r: usize, k: usize, lines: usize, hint: Option<&str>) -> String {
    let attr = hint.map(|h| format!("{h}\n")).unwrap_or_default();
    let mut s = String::new();
    for i in 0..r {
        let j = (i + 1) % r;
        s += &format!(
            "{attr}fn m{i}(x: u64, n: Int) -> u64 {{\n    if n <= 0 {{ return x }} else {{ () }};\n    let a = x;\n"
        );
        for t in 0..lines {
            let (sh, m) = (t % 31 + 1, 11400714819323198485u64 - t as u64);
            s += &format!("    a = bit_xor(a, shr_proved(a, {sh}u32)) *% {m}u64;\n");
        }
        for t in 0..k {
            s += &format!("    a = m{j}(a +% {t}u64, n -% {});\n", t + 1);
        }
        s += "    a\n}\n";
    }
    s + "fn main() -> Int {\n    let s: u64 = 0u64;\n    for i in 0..10 { s = s +% m0(wrap<Int, u64>(i), 8) };\n    wrap<u64, Int>(rem_proved(s, 1000u64))\n}\n"
}

/// `src`'s hinted build (`file`, `-O`) within `limit`: its demotion notes, each split into the
/// function it names and the rest after its `at file:line`, checked to name the line of
/// `fn <name>(`; and its run, which must print what the unhinted build of `plain` prints.
fn bounded(name: &str, src: &str, plain: &str, limit: Duration) -> Vec<(String, String)> {
    let dir = Scratch::new("inline-bounded");
    let file = format!("{name}.w");
    std::fs::write(dir.join(&file), src).expect("write the program");
    std::fs::write(dir.join("plain.w"), plain).expect("write the program");
    let start = Instant::now();
    let (code, _, err) = weir(dir.path(), &["build", "-O", "-o", "hinted", &file], None);
    let took = start.elapsed();
    assert_eq!(code, Some(0), "{err}");
    assert!(took < limit, "{took:?}");
    let notes: Vec<(String, String)> = (err.lines())
        .filter_map(|n| {
            let (fname, rest) = n.strip_prefix("note: `")?.split_once('`')?;
            let line = 1
                + (src.lines())
                    .position(|l| l.starts_with(&format!("fn {fname}(")))
                    .unwrap_or_else(|| panic!("{n}"));
            let rest = rest.strip_prefix(&format!(
                " at {file}:{line} is inlined as #[inline], not #[inline(always)]: "
            ));
            Some((
                fname.to_string(),
                rest.unwrap_or_else(|| panic!("{n}")).to_string(),
            ))
        })
        .collect();
    let (code, _, err) = weir(dir.path(), &["build", "-O", "-o", "plain", "plain.w"], None);
    assert_eq!(code, Some(0), "{err}");
    let want = run_bin(&dir.join("plain"), &host_names());
    assert!(want.starts_with("outcome: value "), "{want}");
    assert_eq!(run_bin(&dir.join("hinted"), &host_names()), want);
    notes
}

/// The function budget (`native::budget`): the generator at depth 16 with every `h` marked
/// `#[inline(always)]`, which unbounded made clang abort after 18 s (the review's P1-1; depth 13
/// built in 92 s), builds in about the unhinted time, notes each demoted `h` at its `fn` line
/// with what it would add to the function past the budget and that function's total, and prints
/// what the unhinted build prints (`weir run` runs out of fuel on it). Which `h`s are demoted is
/// the budget's number at work: half or twice 4,096 demotes others.
#[test]
fn the_always_budget_bounds_a_doubling_chain() {
    let src = doubling_chain(16, Some("#[inline(always)]"));
    let notes = bounded(
        "cliff",
        &src,
        &doubling_chain(16, None),
        Duration::from_secs(30),
    );
    let budget = native::budget::BUDGET.function;
    let mut demoted = Vec::new();
    for (name, why) in &notes {
        let words: Vec<&str> = why.split_whitespace().collect();
        let number = |at: usize| {
            words
                .get(at)
                .and_then(|w| w.trim_end_matches(',').parse::<u64>().ok())
        };
        let (adds, total) = (number(7), number(17));
        assert!(
            adds.is_some_and(|a| total.is_some_and(|t| a <= t && t > budget)),
            "{name}: {why}"
        );
        let into = words
            .get(11)
            .and_then(|w| w.strip_prefix("`h"))
            .and_then(|w| w.strip_suffix('`'));
        let into: usize = into
            .and_then(|i| i.parse().ok())
            .unwrap_or_else(|| panic!("{why}"));
        let want = format!(
            "inlined at every call it would add {} lowered statements to `h{into}` (cliff.w:{}), whose `always` callees add {}, past the budget of {budget}",
            adds.unwrap_or_default(),
            2 + 6 * into,
            total.unwrap_or_default()
        );
        assert_eq!(*why, want, "{name}");
        demoted.push(name.clone());
    }
    assert_eq!(demoted, ["h9", "h2"], "{notes:?}");
}

/// A recursion of `always` functions (the review's ring of six, each calling the next at six
/// sites: 71.6 s against 0.08 s unhinted, no note, and a ring of eight with 40-line bodies the
/// OOM killer at 12 GB) is demoted whole: it builds in about the unhinted time, notes each of
/// its functions and the one it calls, and prints what the unhinted build prints.
#[test]
fn the_always_budget_bounds_a_ring() {
    let src = ring(6, 6, 5, Some("#[inline(always)]"));
    let notes = bounded("ring", &src, &ring(6, 6, 5, None), Duration::from_secs(30));
    let want: Vec<(String, String)> = (0..6)
        .map(|i| {
            let j = (i + 1) % 6;
            let why = format!(
                "it calls `m{j}` (ring.w:{}), which reaches it again, and LLVM inlines a recursion of `always` functions around without end",
                2 + 17 * j
            );
            (format!("m{i}"), why)
        })
        .collect();
    assert_eq!(notes, want);
}

/// The review's linear case (round r14255, `d/gen.py`): one function `big` of `lines` mixing
/// lines, marked `hint` when given, called once from each of `callers` functions `main` calls.
fn many_callers(lines: usize, callers: usize, hint: Option<&str>) -> String {
    let attr = hint.map(|h| format!("{h}\n")).unwrap_or_default();
    let mut s = format!("{attr}fn big(x: u64) -> u64 {{\n    let a = x;\n");
    for i in 0..lines {
        s += &match i % 3 {
            0 => format!(
                "    if bit_and(a, {}u64) == 0u64 {{ a = a +% {i}u64 }} else {{ () }};\n",
                1u64 << (i % 60)
            ),
            _ => format!(
                "    a = bit_xor(a, shr_proved(a, {}u32)) *% {}u64;\n",
                i % 31 + 1,
                11400714819323198485u64 - 7 * i as u64
            ),
        };
    }
    s += "    a\n}\n";
    for j in 0..callers {
        s += &format!("fn site{j}(x: u64) -> u64 {{ big(x +% {j}u64) }}\n");
    }
    s += "fn main() -> Int {\n    let s: u64 = 0u64;\n    for i in 0..3 {\n        let x = wrap<Int, u64>(i);\n";
    for j in 0..callers {
        s += &format!("        s = s +% site{j}(x);\n");
    }
    s + "    };\n    wrap<u64, Int>(rem_proved(s, 200u64))\n}\n"
}

/// The program budget: one `always` function called from many functions, within the function
/// budget in each, past the program's together (the review's 3,000 callers of a
/// 4,000-statement function took 111 s at 10 GB, 4,000 were killed at 12 GB, with no note), is
/// demoted, noted with what it would add over the program, and runs as the unhinted build.
#[test]
fn the_always_budget_bounds_the_program() {
    let src = many_callers(50, 60, Some("#[inline(always)]"));
    let notes = bounded(
        "callers",
        &src,
        &many_callers(50, 60, None),
        Duration::from_secs(30),
    );
    let program = native::budget::BUDGET.program;
    assert_eq!(notes.len(), 1, "{notes:?}");
    let (name, why) = &notes[0];
    assert_eq!(name, "big");
    let words: Vec<&str> = why.split_whitespace().collect();
    let number = |at: usize| {
        words
            .get(at)
            .and_then(|w| w.trim_end_matches(',').parse::<u64>().ok())
    };
    let (adds, total) = (number(7), number(17));
    assert!(adds.is_some_and(|a| a > program) && adds == total, "{why}");
    let want = format!(
        "inlined at every call it would add {} lowered statements over the program, whose `always` functions add {}, past the program's budget of {program}",
        adds.unwrap_or_default(),
        total.unwrap_or_default()
    );
    assert_eq!(*why, want);
}

/// The review's wide tree (round r14255, `b/gen.py 10 100 5`): a five-line `always` `leaf`,
/// a hundred `always` `mid`s each calling it at ten sites, one `root` calling each `mid`. The
/// shared leaf is demoted first (the largest-addition rule demoted 91 `mid`s), then the fewest
/// `mid`s that bring `root` within the budget; the build prints ten notes and counts the rest.
#[test]
fn a_wide_tree_demotes_its_leaf_first_and_counts_its_notes() {
    let mut src = String::from("#[inline(always)]\nfn leaf(x: u64) -> u64 {\n    let a = x;\n");
    for i in 0..5u64 {
        let m = 11400714819323198485u64 - i;
        src += &format!(
            "    a = bit_xor(a, shr_proved(a, {}u32)) *% {m}u64;\n",
            i + 1
        );
    }
    src += "    a\n}\n";
    for j in 0..100 {
        src += &format!("#[inline(always)]\nfn mid{j}(x: u64) -> u64 {{\n    let a = x;\n");
        for i in 0..10 {
            src += &format!("    a = leaf(a +% {}u64);\n", i + j);
        }
        src += "    a\n}\n";
    }
    src += "fn root0(x: u64) -> u64 {\n    let a = x;\n";
    for j in 0..100 {
        src += &format!("    a = mid{j}(a);\n");
    }
    src += "    a\n}\nfn main() -> Int {\n    let s: u64 = 0u64;\n    for i in 0..3 { s = s +% root0(wrap<Int, u64>(i)) };\n    wrap<u64, Int>(rem_proved(s, 1000u64))\n}\n";
    let dir = Scratch::new("inline-wide");
    std::fs::write(dir.join("wide.w"), &src).expect("write the program");
    let (code, _, err) = weir(
        dir.path(),
        &["build", "-O", "--emit-llvm", "-o", "wide.ll", "wide.w"],
        None,
    );
    assert_eq!(code, Some(0), "{err}");
    let notes: Vec<&str> = err.lines().filter(|l| l.starts_with("note:")).collect();
    assert_eq!(notes.len(), 11, "{err}");
    assert!(notes[0].starts_with("note: `leaf` at wide.w:2 "), "{err}");
    assert!(
        notes[1..10].iter().all(|n| n.starts_with("note: `mid")),
        "{err}"
    );
    let more = "note: and 14 more functions are inlined as #[inline], not #[inline(always)]";
    assert_eq!(notes[10], more);
}

/// At `-O0` the budget does not run: a program it would demote at `-O` notes nothing and no
/// unit of it carries a hint.
#[test]
fn no_budget_without_optimising() {
    let dir = Scratch::new("inline-o0");
    std::fs::write(
        dir.join("cliff.w"),
        doubling_chain(16, Some("#[inline(always)]")),
    )
    .expect("write the program");
    let (code, out, err) = weir(dir.path(), &["build", "--emit-llvm", "cliff.w"], None);
    assert_eq!(code, Some(0), "{err}");
    assert!(!err.contains("note:"), "{err}");
    let marks = [" inlinehint {", " alwaysinline {", " noinline {"];
    for l in out
        .lines()
        .filter(|l| l.starts_with("define") && l.contains("@w.fn_"))
    {
        assert!(!marks.iter().any(|m| l.ends_with(m)), "{l}");
    }
}

/// `main` takes a hint as any function does (ruling 6 as amended): each form is on its
/// instance's `define` at `-O`, and the binary, which C `main` enters through it, prints what
/// `weir run` prints.
#[test]
fn a_hinted_main_is_built_and_run() {
    let dir = Scratch::new("inline-main");
    for (hint, mark) in [
        ("#[inline]", " inlinehint {"),
        ("#[inline(always)]", " alwaysinline {"),
        ("#[inline(never)]", " noinline {"),
        ("#[cold]", " cold noinline {"),
    ] {
        let src = format!(
            "fn twice(x: Int) -> Int {{ x +% x }}\n{hint}\nfn main() -> Int {{ twice(21) }}\n"
        );
        std::fs::write(dir.join("main.w"), &src).expect("write the program");
        let (code, ir, err) = weir(dir.path(), &["build", "-O", "--emit-llvm", "main.w"], None);
        assert_eq!(code, Some(0), "{err}");
        let define = (ir.lines())
            .find(|l| l.starts_with("define") && l.contains("@w.fn_main."))
            .expect("main's instance");
        assert!(define.ends_with(mark), "{hint}: {define}");
        let (code, _, err) = weir(dir.path(), &["build", "-O", "-o", "main", "main.w"], None);
        assert_eq!(code, Some(0), "{err}");
        let (_, interp, _) = weir(dir.path(), &["run", "main.w"], None);
        assert_eq!(run_bin(&dir.join("main"), &host_names()), interp, "{hint}");
    }
}

/// A `#[test]` function takes a hint as any function does (ruling 6 as amended): its instance's
/// `define` carries it when it is the binary's root (`weir test --native`), and it runs there as
/// interpreted.
#[test]
fn a_hinted_test_is_built_and_run() {
    let src = "fn twice(x: Int) -> Int { x +% x }\n\
               #[test]\n#[inline(never)]\n\
               fn doubles[p: Panic]() -> Unit { if twice(21) == 42 { event(\"doubled\") } else { p.panic(\"no\") } }\n\
               fn main() -> Int { 0 }\n";
    let path = Path::new("hinted_test.w");
    let an = file_analysis(path, src);
    let checked = typed(&an);
    let opts = EmitOpts {
        entry: Some("doubles"),
        ..EmitOpts::new(an.sources())
    };
    let ir = native::emit_llvm(&checked, opts)
        .expect("inside the slice")
        .ir;
    let define = (ir.lines())
        .find(|l| l.starts_with("define") && l.contains("@w.fn_doubles."))
        .expect("the test's instance");
    assert!(define.ends_with(" noinline {"), "{define}");
    let build = BuildOpts {
        opt: OptLevel::O2,
        ..BuildOpts::O0
    };
    let coins = weir::coins::CoinPath::default();
    let out = native::run_test(&checked, an.sources(), "doubles", &coins, build).expect("runs");
    let got = String::from_utf8_lossy(&out.stdout);
    assert_eq!(got, "outcome: value ()\ntrace: doubled\n");
}

/// The tests/std programs the hinted differential builds: those whose path hashes into the first
/// `SAMPLE_PERCENT` of a hundred buckets under `SAMPLE_SEED` (`hinted_builds_print_what_unhinted_ones_print`),
/// 305 of 373. All 373 took 1,761 CPU-seconds on 4 cpus (`perf stat -e task-clock`, round
/// r14255), past the gate's 1,500 for this differential; all 373 printed alike.
const SAMPLE_SEED: u64 = 14255;
const SAMPLE_PERCENT: u64 = 80;

/// FNV-1a of `s`, from `seed`.
fn bucket(s: &str, seed: u64) -> u64 {
    (s.bytes()).fold(0xcbf2_9ce4_8422_2325 ^ seed, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3)
    }) % 100
}

/// The hints `hinted_builds_print_what_unhinted_ones_print` builds with reach the IR, or that
/// differential compares a build with itself: `HintAll::Every(Never)` marks every unit of
/// tests/std/heap.weir `noinline`, and the seeded quarter sample marks the units its hash picks
/// `alwaysinline` (with lowering's own marks), pinned by name: a change to the sampler changes
/// what the differential covers and what it costs (decision 14414).
#[test]
fn the_differentials_hints_reach_the_ir() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/std/heap.weir");
    let src = std::fs::read_to_string(&path).expect("read tests/std/heap.weir");
    let an = file_analysis(&path, &src);
    let checked = typed(&an);
    let defines = |hint_all: HintAll| -> Vec<String> {
        let opts = EmitOpts {
            hint_all: Some(hint_all),
            ..EmitOpts::new(an.sources())
        };
        let ir = native::emit_llvm(&checked, opts).expect("in the slice").ir;
        (ir.lines())
            .filter(|l| l.starts_with("define") && l.contains("@w."))
            .map(str::to_string)
            .collect()
    };
    let never = defines(HintAll::Every(InlineHint::Never));
    assert!(never.len() > 20, "{never:?}");
    assert!(
        never.iter().all(|l| l.ends_with(" noinline {")),
        "{never:?}"
    );
    let sample = defines(HintAll::AlwaysSample {
        seed: SAMPLE_SEED,
        one_in: 4,
    });
    // Each unit's symbol less lowering's number, which moves with no change to the sample.
    let always: Vec<&str> = (sample.iter())
        .filter(|l| l.ends_with(" alwaysinline {"))
        .filter_map(|l| l.split_once("@w.")?.1.split_once('(')?.0.rsplit_once('.'))
        .map(|(s, _)| s)
        .collect();
    assert_eq!(
        always,
        [
            "fn_Buf__std__buf__get_ref_Int_",
            "cl_Ord__std__cmp__Int_cmp",
            "fn_Option__copied_Int_",
            "fn_fill",
            "fn_sift_down__std__heap_Int_",
            "fn_Buf__std__buf__get_ref_checked_Int_",
            "drop_Buf__std__buf_Int_",
            "fn_BinaryHeap__std__heap__with_capacity_Int_",
            "drop_BinaryHeap__std__heap_Int_",
        ],
        "{sample:#?}"
    );
}

/// No hint changes what a program prints (the hint is native code's alone, and no mark of
/// lowering's carries correctness): each tests/std program of the sample, over the embedded std,
/// built at `-O2` with every lowered unit `#[inline(never)]`, then every unit `#[inline]`, then
/// a seeded quarter of its units `#[inline(always)]` (held to the budget, as a user's are),
/// prints with `--report` what its unhinted `-O2` build prints, on the simulated device with one
/// thread per `par`. A landing builds those of its scope (`Landing`).
#[test]
fn hinted_builds_print_what_unhinted_ones_print() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<_> = common::case_files_ext(root, "tests/std", "weir")
        .into_iter()
        .filter(|p| {
            bucket(
                &p.strip_prefix(root).unwrap_or(p).to_string_lossy(),
                SAMPLE_SEED,
            ) < SAMPLE_PERCENT
        })
        .collect();
    assert!(!files.is_empty(), "no programs in tests/std/");
    let cpu = host_names();
    let hints = [
        None,
        Some(HintAll::Every(InlineHint::Never)),
        Some(HintAll::Every(InlineHint::Hint)),
        Some(HintAll::AlwaysSample {
            seed: SAMPLE_SEED,
            one_in: 4,
        }),
    ];
    let failures: Vec<String> = common::par_map(&covered(files), |path| {
        let label = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let src = std::fs::read_to_string(path).expect("read std program");
        let an = file_analysis(path, &src);
        let checked = typed(&an);
        let dir = Scratch::new("inline-std");
        let mut want: Option<String> = None;
        for hint_all in hints {
            let opts = EmitOpts {
                isa: native::target_isa(native::Target::HOST).expect("the host's features"),
                hint_all,
                ..EmitOpts::new(an.sources())
            };
            let ir = match native::emit_llvm(&checked, opts) {
                Ok(e) => e.ir,
                Err(o) => return Some(format!("{label} {hint_all:?}: outside the slice: {o:?}")),
            };
            let bin = dir.join("bin");
            let build = BuildOpts {
                opt: OptLevel::O2,
                ..BuildOpts::O0
            };
            if let Err(e) = native::compile_llvm(&ir, &bin, build) {
                return Some(format!("{label} {hint_all:?}: {e:?}"));
            }
            let out = Command::new(&bin)
                .env("WEIR_DEVICE", "sim")
                .env("WEIR_CPU", &cpu)
                .rt(&["--report", "--sequential-par"])
                .output_within(RUN_LIMIT)
                .expect("run");
            let got = String::from_utf8_lossy(&out.stdout).into_owned();
            match &want {
                None => want = Some(got),
                Some(w) if *w != got => {
                    return Some(format!("{label} {hint_all:?}:\nwant:\n{w}got:\n{got}"));
                }
                Some(_) => {}
            }
        }
        None
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
