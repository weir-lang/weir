//! What the checker proved, stated to LLVM (design decision 94; src/native/llvm/claims.rs): a
//! `range` on a parameter or result its facts bound, `!range` on a `Bool`'s load, and under
//! `--assume-claims` an `llvm.assume` of a relation between two values a call holds; and the
//! trap-checked build that tests each claim where it would be stated, the regression gate of the
//! whole class.

use super::*;

/// `upto`'s `ensures` bounds its result, `bit`'s and `neg`'s `requires` their parameters, `pick`
/// loads a `Bool`; `get`'s, `pos`'s and `span`'s `requires` relate parameters, `scan`'s `ensures`
/// its result to a length passed and `lower`'s its result to its second parameter.
const SITES: &str = "fn upto(keys: &[u64; 31], k: u64) -> usize ensures result <= 31 {
    let i = 0usize;
    while i < 31 && keys[i] < k {
        i += 1;
    };
    if i < 31 { i } else { 31 }
}

fn bit(i: u32, x: u64) -> u64 requires i < 64 {
    (x >> i) & 1
}

fn pick(b: Bool, x: u64) -> u64 {
    if b { x } else { 0 }
}

fn get(s: &[u64], i: usize) -> u64 requires i < s.len {
    s[i]
}

fn span(a: i64, b: i64, c: i64) -> i64 requires a < b, b <= c {
    b
}

fn neg(x: i64) -> i64 requires x > -5, x < 100 {
    x
}

fn scan(k: u64, s: &[u64]) -> usize ensures result <= s.len {
    let i = 0usize;
    while i < s.len() && s[i] != k {
        i += 1;
    };
    if i <= s.len() { i } else { s.len() }
}

fn pos(k: u64, s: &[u64], i: usize) -> u64 requires i < s.len {
    s[i] +% k
}

fn lower(k: u32, n: u64) -> u64 ensures result <= n {
    if k < 2 { 0 } else { n }
}

fn main() -> u64 {
    let keys = [0u64; 31];
    let j = 0usize;
    while j < 31 {
        if coin() { keys[j] = 7 };
        j += 1;
    };
    let flags = [coin(), false];
    let a = if coin() { 63u32 } else { 2u32 };
    let i = upto(&keys, 3);
    let at = scan(7, &keys);
    let n = if i < 31 { keys[i] } else { 1 };
    let g = if at < 31 { get(&keys, at) } else { 0 };
    let p = if at < 31 { pos(1, &keys, at) } else { 0 };
    let b = if a < 64 { bit(a, n) } else { 0 };
    let w = (span(1, 2, 3) +% neg(3)).wrap::<u64>();
    n +% g +% p +% lower(a, n) +% b +% w +% pick(flags[0], n)
}
";

/// `walk`'s `requires i <= 64` holds of an argument read from a `Cursor` in a `Buf`, whose
/// invariant LLVM cannot see: stated as `walk`'s parameter range, it folds the bounds test of
/// `at`, inlined there at -O2, which LLVM keeps without it (three `@weir_rt_fatal` calls at
/// 49362badd).
const WALK: &str = "use std::buf::{Buf};

struct Cursor: forget copy invariant at <= 64 {
    at: usize,
    seed: u64,
}

fn at(t: &[u64; 65], i: usize) -> u64 with Panic {
    t[i]
}

fn walk(t: &[u64; 65], i: usize, n: u64) -> u64 with Panic requires i <= 64 {
    if n == 0 {
        at(t, i)
    } else if i < 64 {
        at(t, i) +% walk(t, i + 1, n - 1)
    } else {
        at(t, i) +% walk(t, 0, n - 1)
    }
}

fn main() -> u64 with Panic, Alloc {
    let t = [0u64; 65];
    let cs: Buf<Cursor> = Buf::new();
    let j = 0usize;
    let acc = 0u64;
    while j < 65 {
        if coin() { acc +%= 7 };
        t[j] = acc;
        if j <= 64 { cs.push(Cursor { at: j, seed: acc }) };
        j += 1;
    };
    let s = 0u64;
    let k = 0usize;
    while k < cs.len() {
        let c = cs.get(k);
        s +%= walk(&t, c.at, 3) +% c.seed;
        k += 1;
    };
    s
}
";

/// The surface program `src`'s analysis.
fn surface(src: &str) -> weir::Analysis {
    file_analysis(Path::new("claims.weir"), src)
}

/// The IR of surface program `src`, its claims as `claims` says.
fn surface_ir(src: &str, claims: ClaimMode) -> String {
    let an = surface(src);
    let emit = EmitOpts {
        claims,
        ..EmitOpts::new(an.sources())
    };
    native::emit_llvm(&typed(&an), emit)
        .expect("inside the slice")
        .ir
}

/// The text of the function of `ir` whose `define` line names `name`.
fn function<'i>(ir: &'i str, name: &str) -> &'i str {
    let f = (ir.split("\ndefine "))
        .find(|f| f.lines().next().is_some_and(|h| h.contains(name)))
        .unwrap_or_else(|| panic!("no {name} in the IR:\n{ir}"));
    &f[..f.find("\n}").unwrap_or(f.len())]
}

/// `upto`'s `ensures result <= 31` is its result's range where it is defined and where it is
/// called; `bit`'s `requires i < 64` its parameter's, both places, and `neg`'s signed bounds
/// theirs; a `Bool` loads with `!range`; and, by default, no relation is assumed and nothing
/// is tested.
#[test]
fn facts_bounding_one_value_are_ranges() {
    let ir = surface_ir(SITES, ClaimMode::Stated);
    let upto = function(&ir, "@w.fn_upto.");
    assert!(
        upto.starts_with("internal range(i64 0, 32) i64 @w.fn_upto."),
        "{upto}"
    );
    let main = function(&ir, "@w.fn_main.");
    assert!(
        main.contains("call range(i64 0, 32) i64 @w.fn_upto."),
        "{main}"
    );
    let bit = function(&ir, "@w.fn_bit.");
    assert!(bit.contains("(i32 range(i32 0, 64) %arg."), "{bit}");
    assert!(main.contains("@w.fn_bit.") && main.contains("(i32 range(i32 0, 64) %t."));
    let neg = function(&ir, "@w.fn_neg.");
    assert!(neg.contains("(i64 range(i64 -4, 100) %arg.0)"), "{neg}");
    let pick = function(&ir, "@w.fn_pick.");
    assert!(pick.contains(", !range !{i8 0, i8 2}"), "{pick}");
    assert!(!ir.contains("@weir.claim"), "a stated claim is not tested");
    assert!(
        !ir.contains("@llvm.assume"),
        "a relation is assumed only when asked"
    );
}

/// Under `--assume-claims`: `get`'s `requires i < s.len` and `span`'s `requires a < b, b <= c`
/// relate parameters, by their types' order: assumed at entry; `scan`'s `ensures result <=
/// s.len` relates its result to the length passed: assumed after the call.
#[test]
fn facts_relating_two_values_are_assumed() {
    let ir = surface_ir(SITES, ClaimMode::Assumed);
    let entry = |name: &str| {
        let f = function(&ir, name);
        f[..f.find("bb0:").expect("a first block")].to_string()
    };
    let get = entry("@w.fn_get.");
    assert!(
        get.contains(" = icmp ult i64 %arg.1, %arg.0.len\n  call void @llvm.assume(i1 %"),
        "{get}"
    );
    let span = entry("@w.fn_span.");
    assert!(
        span.contains(" = icmp slt i64 %arg.0, %arg.1\n")
            && span.contains(" = icmp sle i64 %arg.1, %arg.2\n"),
        "{span}"
    );
    // After the call, the result against the length word passed for `s`, the second argument.
    let main = function(&ir, "@w.fn_main.");
    let call = (main.lines())
        .find(|l| l.contains(" = call i64 @w.fn_scan."))
        .expect("scan is called");
    let result = call.split(" = ").next().expect("a result").trim();
    let len = call
        .rsplit("i64 ")
        .next()
        .expect("a length")
        .trim_end_matches(')');
    let after = &main[main.find(call).expect("the call") + call.len()..];
    let next = after.lines().take(3).collect::<Vec<_>>().join("\n");
    assert!(
        next.contains(&format!(" = icmp ule i64 {result}, {len}\n"))
            && next.contains("call void @llvm.assume"),
        "{call}{next}"
    );
}

/// A claim LLVM cannot find for itself folds a test it kept: `walk`'s parameter range lets -O2
/// drop the bounds test of `at` inlined into it, and the program still runs as interpreted.
#[test]
fn a_parameter_range_folds_a_bounds_test_llvm_kept() {
    let an = surface(WALK);
    inside("walk.weir", &an);
    let opt = optimised(&surface_ir(WALK, ClaimMode::Stated));
    let walk = function(&opt, "@w.fn_walk.");
    assert!(walk.contains("range(i64 0, 65) %arg."), "{walk}");
    assert!(!walk.contains("@weir_rt_fatal"), "{walk}");
}

/// The programs above built to test each claim where it would be stated (`--check-claims`)
/// run as interpreted at -O0 and -O2, each testing some claim, a `Bool`'s load among them, and
/// stating none; `upto` tests its result before it returns; and with `walk`'s range test made
/// false (`i` below 3, where `main` passes up to 64) the binary halts naming the claim.
#[test]
fn checked_claims_run_and_a_false_one_halts() {
    for (label, src) in [("sites.weir", SITES), ("walk.weir", WALK)] {
        match differential_linked(label, &surface(src), &[], Target::HOST, ClaimMode::Checked) {
            Ok(Diff::In(inside)) => {
                let ir = &inside.ir;
                assert!(
                    ir.contains("call void @weir.claim("),
                    "{label}: nothing tested"
                );
                let lines: Vec<&str> = ir.lines().collect();
                let bool_test = lines.windows(2).any(|w| {
                    w[0].contains(" = icmp ult i8 ")
                        && w[0].ends_with(", 2")
                        && w[1].starts_with("  call void @weir.claim(")
                });
                assert!(bool_test, "{label}: no `Bool` load tested");
                assert!(
                    !ir.contains(" range(")
                        && !ir.contains("!range")
                        && !ir.contains("@llvm.assume"),
                    "{label}: a checked claim is not stated"
                );
            }
            other => panic!("{label}: {other:?}"),
        }
    }
    let ir = surface_ir(SITES, ClaimMode::Checked);
    let upto = function(&ir, "@w.fn_upto.");
    let lines: Vec<&str> = upto.lines().collect();
    let tested_returns = lines
        .windows(2)
        .filter(|w| w[0].starts_with("  call void @weir.claim(") && w[1].starts_with("  ret i64 "));
    assert!(tested_returns.count() > 0, "{upto}");
    // A length past the first parameter at entry; a result against a parameter at a return.
    let pos = function(&ir, "@w.fn_pos.");
    assert!(
        pos.contains(" = icmp ult i64 %arg.2, %arg.1.len\n  call void @weir.claim("),
        "{pos}"
    );
    let lower = function(&ir, "@w.fn_lower.");
    assert!(
        lower.contains(", %arg.1\n  call void @weir.claim("),
        "{lower}"
    );
    let ir = surface_ir(WALK, ClaimMode::Checked);
    let walk = function(&ir, "@w.fn_walk.");
    let test = (walk.lines())
        .find(|l| l.contains(" = icmp ult i64 ") && l.ends_with(", 65"))
        .unwrap_or_else(|| panic!("no test of `i <= 64` in walk:\n{walk}"));
    let false_walk = walk.replacen(test, &test.replace(", 65", ", 3"), 1);
    let out = Bin::compile(&ir.replacen(walk, &false_walk, 1), BuildOpts::O0).run(Device::Sim, &[]);
    let out = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.contains("a native claim failed") && out.contains("w.fn_walk."),
        "{out}"
    );
}

/// The claims' regression gate (`--check-claims`): every corpus accept case, `tests/std`
/// program and `examples/core` program inside the slice, built to test each claim where it
/// would be stated, matches the interpreter at -O0 and -O2, so no claim it reaches is false;
/// and some claim is tested in corpus cases and in std programs.
#[test]
fn claims_hold_where_checked() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let corpus = common::case_files(root, "tests/corpus/accept");
    let std = common::case_files_ext(root, "tests/std", "weir");
    let examples = common::example_files("w");
    let all: Vec<(usize, &PathBuf)> = [&corpus, &std, &examples]
        .into_iter()
        .enumerate()
        .flat_map(|(kind, files)| files.iter().map(move |f| (kind, f)))
        .collect();
    let results = common::par_map(&all, |&(kind, path)| {
        let label = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let src = std::fs::read_to_string(path).expect("read program");
        let an = file_analysis(path, &src);
        let r = match differential_linked(&label, &an, &[], Target::HOST, ClaimMode::Checked) {
            Ok(Diff::In(inside)) => Ok(inside.ir.contains("call void @weir.claim(")),
            // An example outside the slice is `examples_differential`'s to judge.
            Ok(_) if kind == 2 => Ok(false),
            Ok(d) => Err(format!("{label}: {d:?}")),
            Err(e) => Err(e),
        };
        (kind, r)
    });
    let mut failures = Vec::new();
    let mut tested = [0usize; 3];
    for (kind, r) in results {
        match r {
            Ok(any) => tested[kind] += usize::from(any),
            Err(e) => failures.push(e),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
    assert!(
        tested[0] > 0 && tested[1] > 0,
        "programs testing a claim (corpus, std, examples): {tested:?}"
    );
}
