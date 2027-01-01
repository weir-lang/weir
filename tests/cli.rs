//! What the command line does that no file of command lines can hold (tests/cases.rs has the rest): a
//! search a signal stops between two paths, `--confine` where nothing confines, `weir explore` over
//! links the test makes, and a library call that renders a note in another file. And where the Rust
//! `weir` does another thing than a case of tests/cases/ says (exit status, verdict, output), what it
//! does (tests/cases/rust.known).
//! `cost` (`tests/cli/cost.rs`): checking array literals costs instructions linear in their length,
//! and the front end's passes (parse, diagnostics, kernel export, printing) linear in the items.
//! `kept_check` (`tests/cli/kept_check.rs`): what a check leaves on disk for the next command.
//! `host_map` (`tests/cli/host_map.rs`): `Dir::map`'s refusals under a cgroup limit.
//! `skill` (`tests/cli/skill.rs`): the skill's pages are short, and the std items they name exist.

mod common;

use std::ffi::OsStr;
use std::path::Path;
use std::process::Command;

use common::{OutputWithin, Scratch};
use weir::Analysis;
use weir::package::FsLoader;
use weir::query::Query;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// `weir <args>` run in `cwd`: (exit code, stdout, stderr).
fn weir_in<S: AsRef<OsStr>>(cwd: &Path, args: &[S]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(cwd)
        .args(args)
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    (
        out.status.code().expect("exit code"),
        String::from_utf8(out.stdout).expect("utf-8 stdout"),
        String::from_utf8(out.stderr).expect("utf-8 stderr"),
    )
}

/// `weir <args> <name>` on `src` saved as `name` in a scratch directory: (exit code, stdout,
/// stderr).
fn run(name: &str, src: &str, args: &[&str]) -> (i32, String, String) {
    let dir = Scratch::new("cli");
    std::fs::write(dir.join(name), src).expect("write program");
    let mut all = args.to_vec();
    all.push(name);
    weir_in(dir.path(), &all)
}

/// `run`'s (exit code, stdout).
fn weir(name: &str, src: &str, args: &[&str]) -> (i32, String) {
    let (code, out, _) = run(name, src, args);
    (code, out)
}

/// The options of `weir build` that the self-hosted `weir` alone has are refused by name, and
/// `--help` does not list them.
#[test]
fn build_says_whose_the_options_of_parts_are() {
    let (_, help, _) = weir_in(Path::new(ROOT), &["build", "--help"]);
    for given in [
        "--whole",
        "--parts",
        "--parts=4",
        "--parts-copy",
        "--parts-copy=0",
    ] {
        let (code, _, err) = run("m.w", "fn main() -> Int { 0 }", &["build", "-O", given]);
        assert_eq!(code, 2, "{err}");
        let flag = given.split('=').next().expect("a name");
        let want = format!("weir: `{flag}` is an option of the `weir` written in Weir ");
        assert!(err.starts_with(&want), "{err}");
        assert!(!help.contains(flag), "{help}");
    }
}

/// 2^48 paths, a loop before each coin paying for a checkpoint: no exploration ends them.
const ENDLESS: &str = "fn spin(n: usize) -> Unit { for _ in 0usize..n { } }
fn main() -> Int {
    let n = 0;
    for _ in 0usize..48usize {
        spin(200usize);
        if coin() { n +%= 1 } else { n +%= 2 }
    };
    n
}
";

/// The numbers of `line` after `before` and up to `after`, each: `explore: 5 paths in 1 s`
/// read with `("explore: ", " paths")`, `(" in ", " s")`.
fn number_in(line: &str, before: &str, after: &str) -> usize {
    let rest = &line[line
        .find(before)
        .unwrap_or_else(|| panic!("{before:?} in {line:?}"))
        + before.len()..];
    let end = rest
        .find(after)
        .unwrap_or_else(|| panic!("{after:?} in {rest:?}"));
    rest[..end]
        .parse()
        .unwrap_or_else(|_| panic!("a number in {line:?}"))
}

/// A held count and its MiB, `<n> … held (<m> MiB)` or `<n> held, <m> MiB`, agree: none hold no
/// bytes, and any hold some (`div_ceil`).
fn held_agrees(held: usize, mib: usize, line: &str) {
    assert_eq!(held == 0, mib == 0, "{line}");
}

/// `weir explore` stopped by SIGTERM or SIGINT (decision 6770) stops between two paths and
/// prints what it reached: the paths run, `interrupted by` the signal, how deep it got (with
/// `--stop-on-failure`, the level every shallower path of which ran) and the checkpoints held,
/// then exits 128 plus the signal. Before it, `--progress 1` prints a line on standard error
/// once a second has passed, not sooner: the signal is sent once the first is read. SIGTERM
/// stops a search on one thread between two paths, SIGINT one on two workers while it waits
/// for a result; a watchdog kills a run the signal does not stop.
#[cfg(unix)]
#[test]
fn explore_stopped_by_a_signal_reports_what_it_reached() {
    use std::io::{BufRead, BufReader, Read};
    use std::process::Stdio;
    unsafe extern "C" {
        // POSIX `kill(2)`, from the C library std links.
        fn kill(pid: i32, sig: i32) -> i32;
    }
    let dir = Scratch::new("cli");
    std::fs::write(dir.join("endless.weir"), ENDLESS).expect("write program");
    let runs: [(i32, &str, &[&str]); 2] = [
        (15, "SIGTERM", &["--jobs", "1"]),
        (2, "SIGINT", &["--jobs", "2", "--stop-on-failure"]),
    ];
    for (signal, name, flags) in runs {
        let mut child = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(dir.path())
            .args(["explore", "--progress", "1", "--max-paths", "100000000"])
            .args(flags)
            .arg("endless.weir")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("run weir");
        let pid = child.id() as i32;
        let (done, watched) = std::sync::mpsc::channel::<()>();
        let watchdog = std::thread::spawn(move || {
            if watched.recv_timeout(common::RUN_LIMIT).is_err() {
                // SAFETY: `kill` reads only its two integers.
                unsafe { kill(pid, 9) };
            }
        });
        let mut err = BufReader::new(child.stderr.take().expect("stderr"));
        let mut line = String::new();
        err.read_line(&mut line).expect("read stderr");
        assert!(line.starts_with("explore: "), "{name}: {line:?}");
        // A second has passed: the report is due once `--progress` seconds have.
        assert!(number_in(&line, " in ", " s,") >= 1, "{line}");
        let held = number_in(&line, "inconclusive, ", " checkpoints held");
        held_agrees(held, number_in(&line, "held (", " MiB)"), &line);
        // SAFETY: as above.
        assert_eq!(unsafe { kill(pid, signal) }, 0, "{name}");
        let mut out = String::new();
        (child.stdout.take().expect("stdout"))
            .read_to_string(&mut out)
            .expect("read stdout");
        let status = child.wait().expect("wait for weir");
        let _ = done.send(());
        watchdog.join().expect("the watchdog");
        assert_eq!(
            status.code(),
            Some(128 + signal),
            "{name}: {status:?}\n{out}"
        );
        // The head, the depth, the checkpoints, then the tally of the paths run, every one of
        // which ended in a value.
        let lines: Vec<&str> = out.lines().collect();
        assert!(lines.len() > 4, "{name}:\n{out}");
        let paths = number_in(lines[0], "paths: ", " (");
        assert!(paths > 0, "{out}");
        let head = format!("paths: {paths} (interrupted by {name}), inconclusive: 0");
        assert_eq!(lines[0], head, "{out}");
        let partial = format!("partial: {paths} of {paths} paths end in an outcome");
        assert_eq!(lines[3], partial, "{out}");
        assert!(
            lines[4..].iter().all(|l| l.starts_with("  value ")),
            "{out}"
        );
        let deep = number_in(lines[1], "depth: at most ", " deviations on a path");
        assert!(deep > 0, "{out}");
        match flags.contains(&"--stop-on-failure") {
            true => {
                // Fewest deviations first: the level it got to is the deepest any path reached.
                let tail = format!(", every path with fewer than {deep} run");
                assert!(lines[1].ends_with(&tail), "{out}");
            }
            false => assert!(lines[1].ends_with(" deviations on a path"), "{out}"),
        }
        let held = number_in(lines[2], "checkpoints: ", " held,");
        held_agrees(held, number_in(lines[2], "held, ", " MiB"), lines[2]);
        assert!(lines[2].ends_with(" MiB"), "{out}");
        assert!(held > 0, "a search this long holds checkpoints:\n{out}");
    }
}

#[path = "cli/mut_gate.rs"]
mod mut_gate;

#[path = "cli/cost.rs"]
mod cost;

#[path = "cli/kept_check.rs"]
mod kept_check;

#[path = "cli/host_map.rs"]
mod host_map;

#[path = "cli/skill.rs"]
mod skill;

#[path = "cli/one_module.rs"]
mod one_module;

/// `for _ in a` over a `copy` array reads no element: the loop of three passes runs in 35
/// units of fuel and not in 34. Bound to a name and discarded, each pass read its element
/// and the run needed 41: the exclusion the round r15526 triage proposed for the `"_"` arm of
/// `lower_for_each` was refuted.
#[test]
fn a_discarding_by_value_loop_reads_no_element() {
    let src = "fn main() -> Int {\n    let a = [1, 2, 3];\n    let t = 0;\n    for _ in a { t = t +% 1 }\n    t\n}\n";
    let (code, out, err) = run("main.weir", src, &["run", "--max-fuel", "35"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("outcome: value 3"), "{out}");
    let (code, out, err) = run("main.weir", src, &["run", "--max-fuel", "34"]);
    assert_eq!(code, 4, "{out}{err}");
    assert!(out.contains("fuel limit exhausted"), "{out}{err}");
}

/// `weir build -O --remarks` lists a call LLVM kept of an `#[inline(always)]` function by its
/// Weir name, and no other remark of LLVM's inliners: a mutual recursion of unhinted functions
/// draws `inline-cost` remarks naming IR functions (`w.fn_b.2 has uninlinable pattern
/// (recursive)`), which the missed-remark pattern took while it was unanchored (round r14255).
#[test]
fn remarks_list_only_kept_always_calls() {
    let src = "\
#[inline(always)]
fn s(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    s(x *% 3u64, n -% 1)
}
fn a(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let y = b(x +% 1u64, n -% 1);
    b(y, n -% 2)
}
fn b(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let y = a(x *% 3u64, n -% 1);
    a(y, n -% 2)
}
fn main() -> Int {
    wrap<u64, Int>(rem_proved(s(5u64, 12) +% a(5u64, 12), 1000u64))
}
";
    let (code, _, err) = run("rec.w", src, &["build", "-O", "--remarks", "-o", "rec"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        err.lines().any(|l| l
            == "rec.w:4:5: remark: `s` is #[inline(always)] and is not inlined (recursive call)"),
        "{err}"
    );
    assert!(
        !err.contains("inline-cost") && !err.contains("w.fn_"),
        "{err}"
    );
}

/// `rings` recursions of two `#[inline(always)]` functions, `a<i>` and `b<i>` calling each other,
/// each demoted by the `always` budget's first rule, with `main` marked `main_hint` when given.
fn always_rings(rings: usize, main_hint: &str) -> String {
    let mut s = String::new();
    for i in 0..rings {
        for (f, g) in [("a", "b"), ("b", "a")] {
            s += &format!(
                "#[inline(always)]\nfn {f}{i}(x: u64, n: Int) -> u64 {{\n    if n <= 0 {{ return x }} else {{ () }};\n    {g}{i}(x +% 1u64, n -% 1)\n}}\n"
            );
        }
    }
    let calls: Vec<String> = (0..rings).map(|i| format!("a{i}(5u64, 9)")).collect();
    format!(
        "{s}{main_hint}fn main() -> Int {{\n    wrap<u64, Int>(rem_proved({}, 1000u64))\n}}\n",
        calls.join(" +% ")
    )
}

/// The `always` budget's notes (`native::budget`, docs/commands.md "Inline hints"), from
/// `weir build -O --emit-llvm`, which runs no clang: ten notes, then how many more, and none
/// such line at exactly ten; a program whose every function is `always`, `main` included, is
/// still held to it; a recursion through a `with` body, which lowering inlines itself, is one;
/// and a generic demoted at two instances is one note, naming the larger addition whichever
/// instance was demoted first (`g<Bool>` in `a_small`, taken first, adds less than `g<Int>` in
/// `b_big`), and the first where the two add alike.
#[test]
fn the_always_budget_notes_what_it_demotes() {
    let notes = |src: &str| -> Vec<String> {
        let (code, _, err) = run("budget.w", src, &["build", "-O", "--emit-llvm"]);
        assert_eq!(code, 0, "{err}");
        (err.lines())
            .filter(|l| l.starts_with("note: "))
            .map(str::to_string)
            .collect()
    };
    let ten = notes(&always_rings(5, ""));
    assert_eq!(ten.len(), 10, "{ten:?}");
    assert!(!ten.iter().any(|n| n.contains("more functions")), "{ten:?}");
    let twelve = notes(&always_rings(6, ""));
    assert_eq!(twelve.len(), 11, "{twelve:?}");
    assert_eq!(
        twelve[10],
        "note: and 2 more functions are inlined as #[inline], not #[inline(always)]"
    );
    let whole = notes(&always_rings(1, "#[inline(always)]\n"));
    assert_eq!(whole.len(), 2, "{whole:?}");

    let through_with = "effect Ask { tail op get(x: u64, n: Int) -> u64; }
handler H for Ask {
    tail get(x: u64, n: Int) { f(x *% 3u64, n -% 1) }
}
#[inline(always)]
fn f(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let y = with a = H { a.get(x +% 1u64, n) };
    with a = H { a.get(y, n -% 1) }
}
fn main() -> Int {
    wrap<u64, Int>(rem_proved(f(5u64, 10), 1000u64))
}
";
    assert_eq!(
        notes(through_with),
        [
            "note: `f` at budget.w:6 is inlined as #[inline], not #[inline(always)]: it calls a `with` body, which reaches it again, and LLVM inlines a recursion of `always` functions around without end"
        ]
    );

    let mut generic =
        String::from("#[inline(always)]\nfn g<T: copy>(x: u64, t: T) -> u64 {\n    let a = x;\n");
    for t in 0..60u64 {
        generic += &format!(
            "    a = bit_xor(a, shr_proved(a, {}u32)) *% {}u64;\n",
            t % 31 + 1,
            11400714819323198485u64 - t
        );
    }
    generic += "    a\n}\nfn a_small(x: u64) -> u64 {\n    let a = x;\n";
    for i in 0..11 {
        generic += &format!("    a = g<Bool>(a +% {i}u64, true);\n");
    }
    for (big, into) in [(20, "b_big"), (11, "a_small")] {
        let mut src = generic.clone() + "    a\n}\nfn b_big(x: u64) -> u64 {\n    let a = x;\n";
        for i in 0..big {
            src += &format!("    a = g<Int>(a +% {i}u64, 1);\n");
        }
        src += "    a\n}\nfn main() -> Int {\n    wrap<u64, Int>(rem_proved(a_small(1u64) +% b_big(2u64), 1000u64))\n}\n";
        let one = notes(&src);
        assert_eq!(one.len(), 1, "{one:?}");
        assert!(
            one[0].starts_with("note: `g` at budget.w:2 is inlined as #[inline], not #[inline(always)]: inlined at every call it would add ")
                && one[0].contains(&format!(" lowered statements to `{into}` ")),
            "{one:?}"
        );
    }
}

/// `weir build -O --remarks` names a kept call of a function still `always`, also where every
/// function is `always` (`main` too), and none of a function the budget demoted: a recursion's
/// `a` and `b`, which LLVM keeps as calls, are `#[inline]` by then (round r14255's merge).
#[test]
fn remarks_name_only_kept_always_marks() {
    let selfrec = "#[inline(always)]
fn s(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    s(x *% 3u64, n -% 1)
}
#[inline(always)]
fn main() -> Int {
    wrap<u64, Int>(rem_proved(s(5u64, 12), 1000u64))
}
";
    let (code, _, err) = run(
        "selfrec.w",
        selfrec,
        &["build", "-O", "--remarks", "-o", "s"],
    );
    assert_eq!(code, 0, "{err}");
    let kept =
        "selfrec.w:4:5: remark: `s` is #[inline(always)] and is not inlined (recursive call)";
    assert!(err.lines().any(|l| l == kept), "{err}");
    let (code, _, err) = run(
        "rings.w",
        &always_rings(1, ""),
        &["build", "-O", "--remarks", "-o", "r"],
    );
    assert_eq!(code, 0, "{err}");
    assert_eq!(err.matches("note: `").count(), 2, "{err}");
    assert!(
        !err.contains("is #[inline(always)] and is not inlined"),
        "{err}"
    );
}

/// Off Linux on x86_64 and aarch64 the runtime installs no confinement, so `weir build --confine`
/// is refused before anything compiles rather than linking a binary that runs unconfined.
#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
#[test]
fn build_confine_is_refused_where_nothing_confines() {
    let (code, _, err) = run(
        "confine.w",
        "fn main() -> Int { 0 }\n",
        &["build", "--confine"],
    );
    assert_ne!(code, 0, "{err}");
    assert!(err.contains(weir::native::confine::UNSUPPORTED), "{err}");
}

/// A callback passed to a bounded callee that diverges only through a capability it uses blames
/// that capability (R-Residual clause 2): inference narrows its bound, and the R-Bound where a
/// diverging handler is supplied names the residual failure first, the capability's clause row
/// beside it (decision 6259).
#[test]
fn bound_names_a_callback_diverging_through_a_capability() {
    let src = "effect E { tail op get() -> Int; }\n\
               handler H for E shared { tail get() { loop {} } }\n\
               fn run(f: fn() -> Int) -> Int within realtime { f() }\n\
               fn go[c: E]() -> Int { run(|| -> Int { c.get() }) }\n\
               fn main() -> Int { with h = H { go[h]() } }\n";
    let (code, _, err) = run("div.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "div.w:5:36: error[R-Bound]: the `E` capability supplied for `c` does not satisfy `go`'s \
         bound: `c: row {names any ground {halt}}` required: R-Residual: `run` runs within \
         `realtime`, so the callback passed for `f` does too, but its residual row contains \
         `diverge`, which `realtime` excludes\n\
         div.w:4:40: note: `c: row {names any ground {halt}}` required here\n\
         div.w:4:28: note: `c: row {names any ground {halt}}` also required: R-BoundSupply: \
         `run` runs within `realtime`, so the callback passed for `f` does too, but the `E` \
         capability `c` it uses has clause row {names any}, not within `realtime`\n"
    );
}

/// A capability whose clause pins its callback argument, supplied for a bound inference
/// narrowed to `any` (R-bound-unpinned-pinning-clause: `helper`'s body moves the task while
/// `h.run` runs), misses `any`, which the R-Bound names with the R-Migrate that requires it;
/// `unpinned` is the miss only of a bound that is not already `any` (decision 6902).
#[test]
fn pinning_clause_against_an_any_bound_names_any() {
    let src = include_str!("corpus/reject/R-bound-unpinned-pinning-clause.w");
    let (code, _, err) = run("pin.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with(
            "pin.w:9:100: error[R-Bound]: the `Run` capability supplied for `h` does not \
             satisfy `helper`'s bound: `h: any` required: R-Migrate: the clause of `h.run` may \
             move the task to another thread while it holds argument 1"
        ),
        "{err}"
    );
    assert!(
        err.ends_with("pin.w:8:56: note: `h: any` required here\n"),
        "{err}"
    );
}

/// A loop's loan nodes, made before its passes (`loan_nodes`), are named by their sites as
/// written (`LoanSite::name`, decision 7320): a borrow `&mut p`, a call result `idm(&mut p)`, a
/// payload binder `o`, as R-Loan's handing list names what an argument may write.
#[test]
fn loop_loan_nodes_are_named_by_their_sites() {
    let head =
        "enum E: forget copy { V(Int), N }\nfn clear(o: &mut E, q: &Int) -> Int { *o = N; *q }\n";
    let loop_of = |body: &str| {
        format!(
            "{head}struct P: forget {{ o: E, d: Int }}\nenum F: forget {{ W(E, Int), M }}\nfn idm(x: &mut P) -> &mut P {{ x }}\nfn main() -> Int {{\n    let t = 0;\n    let j = 0u32;\n    loop {{ if j < 1u32 {{ {body}; j = add_proved(j, 1u32) }} else {{ break }} }};\n    t\n}}\n"
        )
    };
    for (name, body, want) in [
        (
            "result.w",
            "let p = P { o: V(1), d: 2 }; let r = idm(&mut p); t = match &(*r).o { V(q) => clear(&mut (*r).o, q), N => 0 }",
            "hands on argument 1, which may write `idm(&mut p)`, `&mut p`, `p`, together",
        ),
        (
            "binder.w",
            "let f = W(V(1), 2); t = match &mut f { W(o, d) => match &*o { V(q) => clear(o, q), N => 0 }, M => 0 }",
            "hands on argument 1, which may write `&mut f`, `o`, `f`, together",
        ),
    ] {
        let (code, _, err) = run(name, &loop_of(body), &["check", "--format", "short"]);
        assert_eq!(code, 1, "{name}: {err}");
        assert!(err.contains(want), "{name}: {err}");
    }
}

const QUERY_PATH: &str = "tests/cli/query.weir";

/// The program `src` at `path` loaded as `weir query` loads it (`Command::load_options`): with
/// the whole of std.
fn query_load(path: &str, src: &str) -> Analysis {
    let cmd = weir::cli::Command::Query(Query::parse("type", "1:1").expect("a query"));
    Analysis::load(path, src, &FsLoader, cmd.load_options(false))
}

/// `weir query` answers about a std item as the whole-std load does, though `weir check` of the
/// program elaborates only the std items it reaches (surface.md §11): every caller of a std
/// function, std's own included, and "is not a function" for one a header leaves out.
#[test]
fn query_answers_std_items_from_the_whole_std_load() {
    let push = "use std::buf::{Buf};\nfn main() -> Int with Alloc {\n    let b: Buf<Int> = Buf::new();\n    b.push(1);\n    3\n}\n";
    let (code, out, err) = run(
        "q1.weir",
        push,
        &["query", "callers", "std::buf::Buf::push"],
    );
    assert_eq!(code, 0, "{err}");
    // Where in std each call stands moves with std's text: only which modules call is held here.
    let modules = |out: &str| {
        let mut files: Vec<String> = (out.lines())
            .map(|l| l.split_once(':').map_or(l, |(file, _)| file).to_owned())
            .collect();
        files.dedup();
        files
    };
    assert!(out.starts_with("q1.weir:4:5\n"), "{out}");
    assert_eq!(
        modules(&out),
        [
            "q1.weir",
            "<std>/buf.weir",
            "<std>/bytes.weir",
            "<std>/iter.weir",
            "<std>/slice.weir"
        ]
    );
    let find = "use std::bytes::{find};\nfn main() -> Int { 0 }\n";
    let (code, out, err) = run("q2.weir", find, &["query", "callers", "std::bytes::find"]);
    // std::bytes declares `const fn`s, so it is loaded whole (decision 92), not as a header.
    assert_eq!(
        (code, modules(&out)),
        (0, vec!["<std>/bytes.weir".to_owned()]),
        "{err}"
    );
    let decode = "use std::hex::{decode_slice};\nfn main() -> Int { 0 }\n";
    for f in ["take_digits", "nibble"] {
        let path = format!("std::hex::{f}");
        let (code, _, err) = run("q2.weir", decode, &["query", "callers", &path]);
        assert_eq!(
            (code, err.as_str()),
            (2, format!("q2.weir: `{path}` is not a function\n").as_str())
        );
    }
}

/// The playground's hover (`query::hover`) of a std effect named only in a `use` line: the
/// demand-driven elaboration the playground checks with left the effect out, so the lookup
/// misses on it as left out, and the hover answers from the whole-std analysis of the same text,
/// as an analysis loaded with the whole of std does.
#[test]
fn hover_of_a_left_out_std_item_is_the_whole_std_loads() {
    let src = "use std::rand::{Random};\nfn main() {}\n";
    let demand = Analysis::new_surface("main.weir", src, &weir::surface::NoFiles);
    let opts = weir::surface::LoadOptions {
        std: weir::surface::StdLoad::Whole,
        ..Default::default()
    };
    let whole = Analysis::load("main.weir", src, &weir::surface::NoFiles, opts);
    let file = weir::syntax::FileId::ENTRY;
    let at = u32::try_from(src.find("Random").expect("named")).expect("small");
    let left = weir::query::decl_at(&demand, file, at).expect_err("left out on demand");
    assert_eq!(left.name(), "Random__std__rand");
    let shown = weir::query::hover(&whole, &weir::surface::NoFiles, file, at);
    assert_eq!(
        shown.as_deref(),
        Some("effect std::rand::Random {\n    tail op next() -> Int;\n}")
    );
    assert_eq!(
        weir::query::hover(&demand, &weir::surface::NoFiles, file, at),
        shown
    );
}

/// `weir query <kind> <target>` on `an`, answered in process (`weir::cli`): the answer, or the
/// exit code the CLI refuses with.
fn query(an: &Analysis, kind: &str, target: &str) -> Result<String, i32> {
    let q = Query::parse(kind, target).map_err(|_| 2)?;
    let cmd = weir::cli::Command::Query(q);
    match weir::cli::printed(
        an,
        &Default::default(),
        &cmd,
        weir::diagnostics::Layout::Human,
    ) {
        p if p.exit == weir::exit::Exit::Ok => Ok(p.text),
        p => Err(i32::from(p.exit.code())),
    }
}

const QUERY_FIXTURE: &str = include_str!("cli/query.weir");

/// A program with diagnostics: `callers` and `type` still answer, the check's facts do not.
#[test]
fn query_exit_codes_on_diagnostics() {
    let src = QUERY_FIXTURE.replace("c.bump(3)", "c.bump(true)");
    let an = query_load(QUERY_PATH, &src);
    assert_eq!(query(&an, "row", "each").err(), Some(1));
    assert_eq!(query(&an, "residual", "main").err(), Some(1));
    assert!(query(&an, "callers", "each").is_ok());
    assert!(query(&an, "type", "29:11").is_ok());
    let (code, _) = weir("query-bad.weir", &src, &["query", "row", "each"]);
    assert_eq!(code, 1);
}

/// One `weir check` run reports the errors of every phase (surface.md §1 "Errors of every
/// phase"): the S-Name in `next`'s body leaves `next` absent with its signature, and the W-Type of
/// `ready` and the R-OverflowFact of `total` (with its fix adding `Panic` to `total`'s row)
/// follow it, in the text, in `--format json` alike and in that order; `weir elaborate` and
/// `weir run` print the S-Name alone. Exit 1 throughout.
#[test]
fn check_reports_every_phase() {
    let src = "fn next(seq: Int) -> Int {\n    sequence + 1\n}\n\nfn ready(n: Int) -> Bool {\n    n\n}\n\nfn total(a: Int, b: Int) -> Int {\n    a + b\n}\n\nfn main() -> Int {\n    total(next(1), 2)\n}\n";
    let name_error = "phases.weir:2:5: error[S-Name]: `sequence` is not in scope\n";
    let (code, out, err) = run("phases.weir", src, &["check", "--format", "short"]);
    assert_eq!((code, out.as_str()), (1, ""));
    let want = format!(
        "{name_error}{}{}{}",
        "phases.weir:5:26: error[W-Type]: expected `Bool`, found `Int`\n",
        "phases.weir:10:5: error[R-OverflowFact]: `+` may overflow: no fact bounds `a + b` within `Int`; put `Panic` in the row to trap instead, use a wrapping or `checked_` form, or establish it with a dominating `if`\n",
        "phases.weir:9:33: help: add `Panic` to the row of `total`\n",
    );
    assert_eq!(err, want);
    let (code, out) = weir("phases.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1);
    let json = weir::json::Json::parse(&out).expect("json");
    let ds = json
        .get("diagnostics")
        .and_then(|d| d.as_arr())
        .expect("list");
    let at: Vec<(&str, i64)> = (ds.iter())
        .map(|d| {
            let code = d.get("code").and_then(|c| c.as_str()).expect("code");
            let line = (d.get("primary").and_then(|p| p.get("line")))
                .and_then(|l| l.as_i64())
                .expect("line");
            (code, line)
        })
        .collect();
    assert_eq!(at, [("S-Name", 2), ("W-Type", 5), ("R-OverflowFact", 10)]);
    for cmd in ["elaborate", "run"] {
        let (code, out, err) = run("phases.weir", src, &[cmd, "--format", "short"]);
        assert_eq!(
            (code, out.as_str(), err.as_str()),
            (1, "", name_error),
            "{cmd}"
        );
    }
}

/// A surface program's diagnostics name module items by path, in text and JSON alike
/// (surface.md §12), and never by their mangled Core W names.
#[test]
fn surface_messages_speak_surface() {
    let dir = Scratch::new("cli-surface-names");
    std::fs::create_dir_all(dir.join("dev")).expect("temp dir");
    std::fs::write(
        dir.join("dev/meter.weir"),
        "struct Lease: linear {}\n\
         fn give(l: Lease) { discard l }\n\
         pub effect Sensor { fallible fn read() -> Int; }\n\
         pub fn sample() -> Int with Sensor { let l = Lease {}; let v = read(); give(l); v }\n",
    )
    .expect("write module");
    std::fs::write(
        dir.join("main.weir"),
        "use dev::meter::{Sensor, sample};\n\
         handler Fixed for Sensor { tail fn read() { 7 } }\n\
         fn main() -> Int { with Fixed { sample() } }\n",
    )
    .expect("write program");
    let check = |json: bool| {
        let mut args = vec!["check"];
        if json {
            args.extend(["--format", "json"]);
        }
        args.push("main.weir");
        let (code, out, err) = weir_in(dir.path(), &args);
        assert_eq!(code, 1, "{out}{err}");
        out + &err
    };
    let (text, json) = (check(false), check(true));
    for name in ["`dev::meter::sample`", "`l: dev::meter::Lease`"] {
        assert!(text.contains(name), "{name}\nin\n{text}");
        assert!(json.contains(name), "{name}\nin\n{json}");
    }
    assert!(!text.contains("__") && !json.contains("__"), "{text}{json}");

    // Only renamed (module) items are rewritten: a root item and a local of the plain name stay.
    std::fs::write(
        dir.join("m.weir"),
        "pub struct Tx: linear {}\n\
         pub fn mk() -> Tx { Tx {} }\n\
         pub fn eat(t: Tx) { discard t }\n",
    )
    .expect("write module");
    std::fs::write(
        dir.join("main.weir"),
        "use m;\n\
         struct Tx: linear {}\n\
         effect E { fallible fn get() -> Int; }\n\
         handler H for E { fallible fn get() { 1 } }\n\
         fn main() -> Int {\n\
             with H { let mk = Tx {}; let t = m::mk(); let v = get(); discard mk; m::eat(t); v }\n\
         }\n",
    )
    .expect("write program");
    let text = check(false);
    for name in ["`mk: Tx`", "`t: m::Tx`"] {
        assert!(text.contains(name), "{name}\nin\n{text}");
    }
}

/// Committed `.iface` text holding `entries`: the header `weir interface --bless` writes, a blank
/// line, then them (core.md R-Interface, decision 4494).
fn iface(entries: &str) -> String {
    format!("{}\n{entries}", weir::check::INTERFACE_HEADER)
}

/// A scratch package directory: `weir.pkg` holding `manifest`, and `files` (name, text) beside it.
fn package(manifest: &str, files: &[(&str, &str)]) -> Scratch {
    let dir = Scratch::new("pkg");
    std::fs::write(dir.join("weir.pkg"), manifest).expect("write manifest");
    for (file, text) in files {
        std::fs::write(dir.join(file), text).expect("write file");
    }
    dir
}

/// `weir <args> main.w` in `dir`: (exit code, stdout, stderr).
fn in_package(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let mut all = args.to_vec();
    all.push("main.w");
    weir_in(dir, &all)
}

/// Each R-Bound at a call cites only the constraints requiring its component (a `shared` one
/// also `portable`'s), so an unpublished function's `pub` default failure moves to the
/// function exactly when no constraint requires it (decision 1540). `idx`'s inferred `portable`
/// (which its `pub` signature must declare) is not why `io: any` fails, so that failure is
/// still `idx`'s; `g`'s failure of `shared`, which `sh` requires, stays at the call though
/// `g`'s `any` constraint carries `idx`'s relocation.
#[test]
fn package_relocated_default_failure_cites_its_own_constraints() {
    let src = "handler Hop for Io shared strict { once readable() cont k { migrate(); resume k(()) } }\n\
               fn keep[q: Io portable]() -> Unit { () }\n\
               pub fn idx[io: Io]() -> Unit { keep[io](); io.readable() }\n\
               fn main() -> Unit { with io = Hop { idx[io]() } }\n";
    let dir = package("package lib\n", &[("main.w", src), ("main.iface", "")]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:3:12: error[R-Bound]: `idx` is `pub` with no entry in `main.iface` yet, and its undeclared `io: any` takes the `pub` default"),
        "{err}"
    );
    assert!(!err.contains("`io: any` required"), "{err}");

    let src = "handler Hop(mut n: Int) for Io strict { once readable() cont k { self.n = 1; migrate(); resume k(()) } }\n\
               pub fn idx[io: Io]() -> Unit { io.readable() }\n\
               fn sh[q: Io shared]() -> Unit { () }\n\
               fn g[c: Io]() -> Unit { sh[c](); idx[c]() }\n\
               fn main() -> Unit { with io = Hop(0) { g[io]() } }\n";
    let dir = package("package lib\n", &[("main.w", src), ("main.iface", "")]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "main.w:2:12: error[R-Bound]: `idx` is `pub` with no entry in `main.iface` yet"
        ),
        "{err}"
    );
    assert!(
        err.contains("main.w:5:42: error[R-Bound]: the `Io` capability supplied for `c` does not satisfy `g`'s bound: its token may not change threads") && err.contains("`c: shared` required"),
        "{err}"
    );
}

/// A `pub fn` whose signature says nothing of its `Panic` publishes whether it must halt
/// (R-Bound clause 4, R-Interface): `--bless` writes it where the body holds a linear value
/// across the panic and nowhere else, a caller reads it from the entry, an entry asking for
/// more than the body needs is accepted and `--check` reports it narrowable, and a body that
/// comes to need it exceeds its entry. An entry may not contradict a kind the signature writes.
#[test]
fn package_publishes_whether_a_panic_must_halt() {
    let base = "handler CatchPanic for Panic { raise panic(m: Str) { event(\"caught\"); 0 } }\n\
                struct Tx: linear {}\n\
                pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic(\"oob\") } else { i } }\n\
                pub fn held[p: Panic](i: Int) -> Int { let t = Tx {}; let v = idx[p](i); discard t; v }\n";
    let main =
        |f: &str| format!("{base}fn main() -> Int {{ with cp = CatchPanic {{ {f}[cp](1) }} }}\n");
    let dir = package("package lib\n", &[("main.w", &main("idx"))]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let raises = "pub fn idx[p: Panic](i: Int) -> Int\n  bound p: Panic any\n  aborts: p.panic\n  scheduling point: p not quiet\n";
    let halts = |f: &str| {
        format!(
            "pub fn {f}[p: Panic](i: Int) -> Int\n  bound p: Panic {{ panic: terminal }} any\n  scheduling point: p not quiet\n"
        )
    };
    let committed = std::fs::read_to_string(dir.join("main.iface")).expect("blessed");
    assert_eq!(committed, iface(&format!("{}\n{raises}", halts("held"))));
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 0, "{err}");

    std::fs::write(dir.join("main.w"), main("held")).expect("write main.w");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:5:48: error[R-Bound]: the `Panic` capability supplied for `p` does not satisfy `held`'s bound: it supplies `panic: raise`; `p.panic: terminal`, as its interface says; install a `terminal` handler around the call (`PanicIsFatal`)"),
        "{err}"
    );

    let both = iface(&format!("{}\n{}", halts("held"), halts("idx")));
    std::fs::write(dir.join("main.iface"), &both).expect("write main.iface");
    std::fs::write(
        dir.join("main.w"),
        format!("{base}fn main() -> Int {{ 0 }}\n"),
    )
    .expect("write");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 0, "{err}");

    let checked = ["interface", "--check", "main.iface"];
    let (_, out, err) = in_package(dir.path(), &checked);
    assert!(
        out.contains("narrowable") && out.contains("idx") && !out.contains("held"),
        "{out}{err}"
    );

    let neither = committed.replace(" { panic: terminal }", "");
    let neither = neither.replacen("any\n", "any\n  aborts: p.panic\n", 1);
    std::fs::write(dir.join("main.iface"), neither).expect("write main.iface");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains(
            "main.w:4:1: error[R-Interface]: `held`'s body exceeds its declaration in `main.iface`"
        ),
        "{err}"
    );

    for (kind, entry) in [("terminal", ""), ("raise", " { panic: terminal }")] {
        let src = format!(
            "pub fn f[p: Panic {{panic: {kind}}}](i: Int) -> Int {{ if i > 9 {{ p.panic(\"x\") }} else {{ i }} }}\n"
        );
        let text = format!(
            "pub fn f[p: Panic](i: Int) -> Int\n  bound p: Panic{entry} any\n  scheduling point: p not quiet\n"
        );
        let dir = package(
            "package lib\n",
            &[("main.w", &src), ("main.iface", &iface(&text))],
        );
        let (code, _, err) = in_package(dir.path(), &["check", "--lib", "--format", "short"]);
        assert_eq!(code, 1, "{kind}: {err}");
        assert!(err.contains("error[R-Interface]: `f`"), "{kind}: {err}");
    }
}

/// A committed entry may say a function holds its capability's token across that capability's
/// migration `always` (the entry may be above the body's fact, R-Interface). That fact names no
/// migration of the capability supplied, so a caller under inferred bounds checks the token at
/// the call, narrowing its own bound, rather than handing the hold on as its own
/// `holds_tokens` (decision 1540): `outer` needs `ex: portable`, which `main`'s exclusive
/// `Inline`, with state it writes plainly, does not give, and the R-Bound says so (not R-Migrate
/// at `main`'s call; decision 6180).
#[test]
fn package_always_token_hold_entry_is_checked_by_the_caller() {
    let src = "effect Exec { linear op pause() -> Unit; }\n\
               handler Inline(mut n: Int) for Exec { linear pause() cont k { self.n = self.n +% 1; resume k(()) } }\n\
               pub fn twice[ex: Exec migrates]() -> Unit { ex.pause(); ex.pause() }\n\
               fn outer[ex: Exec]() -> Unit { twice[ex]() }\n\
               fn main() -> Int {\n    with ex = Inline(0) { outer[ex]() };\n    0\n}\n";
    let iface = "pub fn twice[ex: Exec]() -> Unit\n  bound ex: Exec\n  scheduling point: always\n  holds the token of ex across its migration: always\n";
    let dir = package("package lib\n", &[("main.w", src), ("main.iface", iface)]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:6:33: error[R-Bound]: the `Exec` capability supplied for `ex` does not satisfy `outer`'s bound: its token may not change threads (its handler has fields and an exclusive receiver, and its clauses write its state plainly; R-ShareCap, R-SharedState); `ex: portable` required"),
        "{err}"
    );
    assert!(!err.contains("error[R-Migrate]"), "{err}");
}

/// A call of a declared function reads its committed entry's `may diverge` and ambient atoms
/// (`runs foreign code`, `performs with no capability: …`), not its body's (the divergence call
/// graph; R-Interface): `b`, committed without either, calls `a`, whose entry was blessed with
/// one while its body now has neither, and is one R-Interface. An extern without a row runs
/// foreign code, one with a row performs its atoms, and so does its caller. Each fact is its own
/// line: `diverge` and `foreign` are never listed among the atoms performed with no capability.
#[test]
fn package_callers_read_a_declared_entrys_reach() {
    let externs =
        "extern \"C\" fn x() -> Int { 1 }\nextern \"C\" fn y() -> Int with { block } { 1 }\n";
    for (body, fact) in [
        ("loop { () }", "may diverge"),
        ("x()", "runs foreign code"),
        ("y()", "performs with no capability: block"),
    ] {
        let v1 = format!(
            "{externs}pub fn a() -> Int {{ {body} }}\npub fn b() -> Int {{ 1 }}\nfn main() -> Int {{ b() }}\n"
        );
        let dir = package("package lib\nunsafe main\n", &[("main.w", &v1)]);
        let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
        assert_eq!(code, 0, "{err}");
        let iface = std::fs::read_to_string(dir.join("main.iface")).expect("iface");
        assert_eq!(iface.matches(fact).count(), 1, "{iface}");
        let performs = usize::from(fact.starts_with("performs"));
        assert_eq!(
            iface.matches("performs with no capability").count(),
            performs,
            "{iface}"
        );
        let v2 = format!(
            "{externs}pub fn a() -> Int {{ 1 }}\npub fn b() -> Int {{ a() }}\nfn main() -> Int {{ b() }}\n"
        );
        std::fs::write(dir.join("main.w"), v2).expect("write main.w");
        let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
        assert_eq!(code, 1, "{err}");
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(err.contains("main.w:4:1: error[R-Interface]: "), "{err}");
    }
}

/// Writes `files` (path, text) under `dir`, making their directories.
fn write_tree(dir: &Path, files: &[(&str, &str)]) {
    for (file, text) in files {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, text).expect("write file");
    }
}

/// A `std/` directory beside an entry is not reached by `use std::…`; a user package named `std`
/// loading its own `map.weir` beside the embedded `std::map` is S-Module, as any two files of
/// one module path are.
#[test]
fn std_root_shadows_and_conflicts() {
    let dir = Scratch::new("std-conflict");
    write_tree(
        dir.path(),
        &[
            ("own/std/cmp.weir", "pub fn shadow() -> Int {\n    1\n}\n"),
            (
                "own/main.weir",
                "use std::cmp::{shadow};\n\nfn main() -> Int {\n    shadow()\n}\n",
            ),
            ("mine/weir.pkg", "package std\n"),
            ("mine/map.weir", "pub fn mine() -> Int {\n    1\n}\n"),
            (
                "mine/main.weir",
                "use map::{mine};\nuse std::map::{HashMap};\n\nfn main() -> Int {\n    mine()\n}\n",
            ),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "own/main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("own/main.weir:1:16: error[S-Name]: module `cmp` has no item `shadow`"),
        "{err}"
    );
    let (code, _, err) = weir_in(
        dir.path(),
        &["check", "--format", "short", "mine/main.weir"],
    );
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "mine/main.weir:2:1: error[S-Module]: `mine/map.weir` and `<std>/map.weir` are both module `std::map`"
        ),
        "{err}"
    );
}

const PKG_DECLARED: &str = "effect Lg { tail op log(m: Str) -> Unit; }\n\
    handler L for Lg { tail log(m: Str) { event(m) } }\n\
    pub fn calm[l: Lg]() -> Unit { let u = U { x: 0 }; destroy[l] u }\n\
    pub fn outer[l: Lg]() -> Unit { calm[l]() }\n\
    pub fn still[l: Lg terminates]() -> Unit { calm[l]() }\n\
    fn main() -> Unit { with l = L { outer[l]() } }\n\
    struct U: destruct { x: Int }\n";

/// A `pub fn`'s committed entry, not its body, is what its callers read (R-Interface, decision
/// 634): `calm`'s, with one line written into it by hand, which stays above the body. A
/// scheduling point it declares is one of `outer` and `still` where the capability they supply
/// has the cause, and their entries do not declare it. `no` is no cause; a row cause `{names any}` holds
/// of no capability and `{names any ground {heap, block, io, halt, thread, foreign}}` of one that may diverge, not `still`'s `terminates` one;
/// `#i` names only a capability past the last, so `#0` reads back as nothing.
#[test]
fn package_declared_entries_are_what_callers_read() {
    let dir = package("package lib\n", &[("main.w", PKG_DECLARED)]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let blessed = std::fs::read_to_string(dir.join("main.iface")).expect("iface");
    let calm = "pub fn calm[l: Lg]() -> Unit\n  bound l: Lg any\n";
    assert!(blessed.contains(calm), "{blessed}");
    let outer = "main.w:4:1: error[R-Interface]: `outer`'s body exceeds its declaration";
    let still = "main.w:5:1: error[R-Interface]: `still`'s body exceeds its declaration";
    let unread = "main.w:3:1: error[R-Interface]: `calm`'s entry in `main.iface` does not read back: `scheduling point: #0 not quiet`";
    for (line, wants) in [
        (
            "scheduling point: l row wider than {Lg}",
            vec![outer, still],
        ),
        ("scheduling point: no", vec![]),
        ("scheduling point: l row wider than {names any}", vec![]),
        (
            "scheduling point: l row wider than {names any ground {heap, block, io, halt, thread, foreign}}",
            vec![outer],
        ),
        ("scheduling point: #0 not quiet", vec![unread]),
    ] {
        let text = blessed.replace(calm, &format!("{calm}  {line}\n"));
        std::fs::write(dir.join("main.iface"), &text).expect("write iface");
        let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
        assert_eq!(code, i32::from(!wants.is_empty()), "{line}\n{err}");
        assert_eq!(err.matches("error[").count(), wants.len(), "{line}\n{err}");
        for want in wants {
            assert!(err.contains(want), "{line}\n{want}\nin\n{err}");
        }
    }
}

/// `weir test` (systems.md §13.1, decision 1050): design §1.6 as a test under `std::sim::world`,
/// and tests that halt, unwind, run out of fuel and fail on one `coin()` path. Each test is its
/// own run, so a failing one stops none of the others; the exit code is the worst test's (9 for
/// an unwind or halt over 4 for an inconclusive run), and `--explore` holds each test to every
/// path.
const TESTS: &str = "use std::time::{Clock};
use std::rand::{Random};
use std::sim::{Draws, world};

fn backoff(tries: Int) -> Int with Clock, Random, Panic {
    let waited = 0;
    let i = 0;
    while i < tries {
        waited += Random.next() % 4;
        i += 1;
    };
    Clock.now() + waited
}

#[test]
fn backoff_waits_four() with Alloc, Panic {
    let t = world(1000, Draws::Seed(42), || backoff(3));
    if t != 1004 { Panic.panic(\"backoff\") }
}

#[test]
fn halts() with Panic {
    event(\"before\");
    Panic.panic(\"boom\")
}

#[test]
fn unwinds() with Throw<Str> {
    Throw.throw(\"thrown\")
}

#[test]
fn spins() {
    loop {}
}

#[test]
fn flips() with Panic {
    if coin() { Panic.panic(\"heads\") }
}
";

/// An inline hint is native code's alone: `weir kernel` and `weir interface` of a program with
/// hints on a function, a generic one, a `pub` one and a clause of each kind print what they
/// print of the program without them (written on the same lines, so every line number agrees).
#[test]
fn kernel_and_interface_drop_inline_hints() {
    let hinted = "effect Ask { tail op get(x: Int) -> Int; fallible op half(x: Int) -> Int; once op hop() -> Unit; linear op step() -> Unit; }\n\
                  handler H for Ask {\n\
                  #[inline(always)] tail get(x: Int) { x +% 1 }\n\
                  #[inline(never)] fallible half(x: Int) { x +% x }\n\
                  #[inline] once hop() cont k { resume k(()) }\n\
                  #[inline(never)] linear step() cont k { resume k(()) }\n\
                  }\n\
                  handler Catch for Throw { #[inline] raise throw(m: Str) { () } }\n\
                  #[inline] fn id<T>(x: T) -> T { x }\n\
                  #[inline(always)] pub fn twice(x: Int) -> Int { x +% x }\n\
                  #[inline(never)] fn ask[a: Ask](x: Int) -> Int { a.hop(); a.step(); a.half(a.get(x)) }\n\
                  fn quit[t: Throw]() -> Unit { t.throw(\"done\") }\n\
                  fn main() -> Int { with c = Catch { quit[c]() }; twice(with h = H { ask[h](id<Int>(5)) }) }\n";
    let plain = ["#[inline] ", "#[inline(always)] ", "#[inline(never)] "]
        .iter()
        .fold(hinted.to_string(), |s, h| s.replace(h, ""));
    assert!(!plain.contains("#["), "{plain}");
    for args in [&["kernel"][..], &["interface"]] {
        let (code, out, err) = run("hinted.w", hinted, args);
        assert_eq!(code, 0, "{args:?}: {err}");
        assert_eq!((code, out, err), run("hinted.w", &plain, args), "{args:?}");
    }
}

/// An arm the variants no pattern names share is one in Core W and one a variant in the model's
/// syntax, so the text of a `match` over 24 payloads doubles 24 times: `weir kernel` gives up at
/// a bound, on that function alone.
#[test]
fn kernel_gives_up_on_a_text_that_doubles() {
    const N: usize = 24;
    let arms: String = (0..N)
        .map(|j| {
            let pats: Vec<&str> = (0..N).map(|i| if i == j { "A(x)" } else { "_" }).collect();
            format!("V({}) => x, ", pats.join(", "))
        })
        .collect();
    let src = format!(
        "enum E: copy {{ A(Int), B, C }}\nenum T: copy {{ V({}) }}\n\
         fn first(t: T) -> Int {{ match t {{ {arms}_ => 0 }} }}\n\
         fn main() -> Int {{ 0 }}\n",
        ["E"; N].join(", ")
    );
    let (_, out, err) = run("wide.weir", &src, &["kernel", "--coverage"]);
    assert!(
        out.contains("a program whose text passes 64 MiB"),
        "{out}{err}"
    );
    assert!(out.contains("fn main (wide.weir:4): inside"), "{out}{err}");
}

/// Tests reaching rejected code, each blocked by its own: a function called directly or through
/// two calls, a handler's clause run through the capability the test installs, a trait `impl`
/// resolved canonically in a generic function, and a struct's drop body; a test reaching none of
/// them runs.
const REACHES: &str = "effect Ask {\n    fn ask() -> Int;\n}\n\n\
    handler Bad for Ask {\n    fn ask() {\n        let x: Int = true;\n        x\n    }\n}\n\n\
    trait Size {\n    fn size(&self) -> Int;\n}\n\n\
    struct P {\n    v: Int,\n}\n\n\
    impl Size for P {\n    fn size(&self) -> Int {\n        let x: Int = true;\n        x\n    }\n}\n\n\
    struct D {\n    v: Int,\n} drop {\n    let x: Int = true;\n}\n\n\
    fn broken() -> Int {\n    let x: Int = true;\n    x\n}\n\n\
    fn mid() -> Int {\n    broken()\n}\n\n\
    fn top() -> Int {\n    mid()\n}\n\n\
    fn uses() -> Int with Ask {\n    ask()\n}\n\n\
    fn measure<T: Size>(t: &T) -> Int {\n    t.size()\n}\n\n\
    fn fine() -> Int {\n    3\n}\n\n\
    #[test]\nfn direct() {\n    let a = broken();\n}\n\n\
    #[test]\nfn through_two_calls() {\n    let a = top();\n}\n\n\
    #[test]\nfn through_a_clause() {\n    with Bad {\n        let v = uses();\n    }\n}\n\n\
    #[test]\nfn through_an_impl() {\n    let p = P { v: 1 };\n    let n = measure(&p);\n}\n\n\
    #[test]\nfn through_a_drop() {\n    let d = D { v: 1 };\n}\n\n\
    #[test]\nfn clean() {\n    let n = fine();\n}\n";

/// Each `not run` line of `out`, `weir test`'s output on `src` saved as `name`, names an error
/// `weir check --lib --format json` reports, by rule and position: never one the run did not print.
fn not_run_causes_are_printed(name: &str, src: &str, out: &str) {
    let (_, json) = weir(name, src, &["check", "--lib", "--format", "json"]);
    let json = weir::json::Json::parse(&json).expect("json");
    let ds = (json.get("diagnostics").and_then(|d| d.as_arr())).expect("list");
    fn text(j: Option<&weir::json::Json>) -> &str {
        j.and_then(|j| j.as_str()).expect("text")
    }
    fn number(j: Option<&weir::json::Json>) -> i64 {
        j.and_then(|j| j.as_i64()).expect("number")
    }
    let printed: Vec<String> = (ds.iter())
        .map(|d| {
            let p = d.get("primary");
            format!(
                "{} at {}:{}:{}",
                text(d.get("code")),
                text(p.and_then(|p| p.get("file"))),
                number(p.and_then(|p| p.get("line"))),
                number(p.and_then(|p| p.get("col")))
            )
        })
        .collect();
    for line in out.lines().filter(|l| l.contains(": not run: ")) {
        if let Some((_, cause)) = line.rsplit_once(": ")
            && cause.contains(" at ")
        {
            assert!(
                printed.iter().any(|p| p == cause),
                "{line}\nnot in {printed:?}"
            );
        }
    }
}

/// The review's programs (round r11349): one helper body's `S-` error makes elaboration remove
/// a `const` whose initialiser reaches it, and with it an inherent `impl` (`S::N` then reads the
/// trait's `N`, `s.kind()` calls the trait's method) or a trait `impl` and, by a cascade
/// `S-Cap`, the function `choice` (`choice(3)` then calls the prelude's built-in). Each test
/// would pass against what is left, and fails against the program written, once the error is
/// gone: a removed declaration keeps every test from running.
const REDIRECTED: [(&str, &str, &str); 3] = [
    (
        "assoc.weir",
        r#"use std::test::{assert_eq};

trait Named {
    const N: Int = 1;
}

struct S {
    v: Int,
}

impl Named for S {}

impl S {
    const N: Int = helper();
}

fn helper() -> Int {
    nosuch();
    2
}

#[test]
fn reads_n() with Panic, Free {
    assert_eq(S::N, 1);
}
"#,
        "assert_eq failed: left 2, right 1",
    ),
    (
        "meth.weir",
        r#"use std::test::{assert_eq};

trait Kind {
    fn kind(&self) -> Int;
}

struct S: copy {
    v: Int,
}

impl Kind for S {
    fn kind(&self) -> Int {
        1
    }
}

impl S {
    const LIMIT: Int = limit();

    fn kind(&self) -> Int {
        2
    }
}

fn limit() -> Int {
    nosuch();
    8
}

#[test]
fn which() with Panic, Free {
    let s = S { v: 0 };
    assert_eq(s.kind(), 1);
}
"#,
        "assert_eq failed: left 2, right 1",
    ),
    (
        "builtin.weir",
        r#"use std::test::{assert_eq};

const K: Int = kvalue();

fn kvalue() -> Int {
    nosuch();
    1
}

trait Size {
    fn size(&self) -> Int;
}

struct P {
    v: Int,
}

impl Size for P {
    fn size(&self) -> Int {
        self.v *% K
    }
}

fn choice(n: Int) -> Int {
    let p = P { v: n };
    p.size() *% 4
}

#[test]
fn chooses() with Panic, Free {
    assert_eq(choice(3), 0);
}
"#,
        "assert_eq failed: left 12, right 0",
    ),
];

#[test]
fn test_runs_nothing_a_removed_declaration_may_have_redirected() {
    let removed = "the errors above removed declarations, so a name may resolve to another item";
    for (name, src, fails) in REDIRECTED {
        let test = src.rsplit_once("fn ").expect("a test").1;
        let test = test.split_once('(').expect("its name").0;
        let blocked =
            format!("test {test}: not run: {removed}\n1 tests: 0 passed, 0 failed, 1 not run\n");
        for args in [
            &["test", "--format", "short"][..],
            &["test", "--format", "short", "--explore"],
        ] {
            let (code, out, err) = run(name, src, args);
            assert_eq!(
                (code, out.as_str()),
                (1, blocked.as_str()),
                "{name} {args:?}: {err}"
            );
            assert!(err.contains("unknown function `nosuch`"), "{name}: {err}");
        }
        let written = src.replace("    nosuch();\n", "");
        let (code, out, err) = run(name, &written, &["test"]);
        assert_eq!(code, 9, "{name}: {out}{err}");
        assert!(out.contains(fails), "{name}: {out}");
    }
    let (name, src, _) = REDIRECTED[0];
    let (code, out, err) = run(name, src, &["test", "--native"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            format!("test reads_n: not run: {removed}\n1 tests: 0 passed, 0 failed, 1 not run\n")
                .as_str()
        ),
        "{err}"
    );
}

/// A test the elaboration removes, its body naming a removed trait `impl`'s method, is listed
/// and counted: a run never prints fewer tests than the file declares.
#[test]
fn test_lists_the_tests_an_error_removed() {
    let src = "const K: Int = k();\n\nfn k() -> Int {\n    nosuch();\n    1\n}\n\n\
               trait Size {\n    fn size(&self) -> Int;\n}\n\n\
               struct P {\n    v: Int,\n}\n\n\
               impl Size for P {\n    fn size(&self) -> Int {\n        K\n    }\n}\n\n\
               fn measure<T: Size>(t: &T) -> Int {\n    t.size()\n}\n\n\
               #[test]\nfn clean() {}\n\n\
               #[test]\nfn via_generic() {\n    let p = P { v: 1 };\n    let n = measure(&p);\n}\n\n\
               #[test]\nfn via_method() {\n    let p = P { v: 1 };\n    let n = p.size();\n}\n";
    let (code, out, err) = run("timpl.weir", src, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test clean: not run: the errors above removed declarations, so a name may resolve to another item\n\
             test via_generic: not run: the errors above removed it\n\
             test via_method: not run: the errors above removed it\n\
             3 tests: 0 passed, 0 failed, 3 not run\n"
        ),
        "{err}"
    );
    let (code, out, err) = run("timpl.weir", &src.replace("    nosuch();\n", ""), &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "test clean: ok\ntest via_generic: ok\ntest via_method: ok\n3 tests: 3 passed, 0 failed\n"
        ),
        "{err}"
    );
    // A removed item cannot leave a name to a `use` import: the two in one scope are an error
    // at the `use` line, in no item, so no Core W is left and only the diagnostics print.
    let dir = Scratch::new("imported");
    write_tree(
        dir.path(),
        &[
            ("util.weir", "pub fn size() -> Int {\n    1\n}\n"),
            (
                "main.weir",
                "use util::{size};\n\nconst K: Int = k();\n\nfn k() -> Int {\n    nosuch();\n    2\n}\n\n\
                 fn size() -> Int {\n    K\n}\n\n#[test]\nfn sized() {\n    let n = size();\n}\n",
            ),
        ],
    );
    let (code, out, err) = weir_in(dir.path(), &["test", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(err.contains("`size` is already in scope"), "{err}");
}

/// A local or parameter named like an item reaches nothing: a clean test runs beside a broken
/// `fn x` though a function it calls binds `x`, and beside a broken `fn k` though std's
/// `assert_eq` reaches code binding `k`. A variable no local binds still names an item: a unit
/// variant reaches its enum, and so the drop body of a type another variant holds. Every
/// `not run` line names a printed error.
#[test]
fn test_a_local_named_like_a_broken_item_reaches_nothing() {
    let local = "fn x() -> Int {\n    let y: Int = true;\n    y\n}\n\n\
                 fn fine() -> Int {\n    let x = 3;\n    x\n}\n\n\
                 #[test]\nfn clean() {\n    let n = fine();\n}\n";
    let std_local = "use std::test::{assert_eq};\n\n\
                     fn k() -> Int {\n    let y: Int = true;\n    y\n}\n\n\
                     #[test]\nfn adds() with Panic, Free {\n    assert_eq(1 + 2, 3);\n}\n";
    for (name, src, ran) in [
        ("local.weir", local, "test clean: ok\n"),
        ("std_local.weir", std_local, "test adds: ok\n"),
    ] {
        let (code, out, err) = run(name, src, &["test", "--format", "short"]);
        assert_eq!(
            (code, out),
            (1, format!("{ran}1 tests: 1 passed, 0 failed\n")),
            "{err}"
        );
        assert!(err.contains("expected `Int`, found `Bool`"), "{err}");
    }
    let variant = "struct D {\n    v: Int,\n} drop {\n    let x: Int = true;\n}\n\n\
                   enum E {\n    A,\n    B(D),\n}\n\n\
                   #[test]\nfn names_a_variant() {\n    let e = E::A;\n}\n";
    let (code, out, err) = run("variant.weir", variant, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test names_a_variant: not run: it reaches `D`, which has an error: W-Type at variant.weir:4:18\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    let (_, out, _) = run("reaches.weir", REACHES, &["test"]);
    not_run_causes_are_printed("reaches.weir", REACHES, &out);
    for (name, src, _) in REDIRECTED {
        let (_, out, _) = run(name, src, &["test"]);
        not_run_causes_are_printed(name, src, &out);
    }
}

/// A test outside the native slice: `deep` hands `guard` a literal naming the callback it was
/// handed, which supplies a closure's capability another handler (decision 1780's limit).
const NATIVE_OUTSIDE: &str =
    "handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }
fn guard(f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let v = match s { Ok(x) => x, Err(m) => 7 };
    if n > 0 { v +% guard(fn[p: Panic] || -> Int { f[p]() +% 1 }, n -% 1) } else { v }
}
#[test]
fn ok() -> Unit { () }
#[test]
fn deep() -> Unit { let v = guard(fn[p: Panic] || -> Int { p.panic(\"outer\") }, 2); () }
";

/// `weir test --native` (decision 1763) builds each test as a native binary's entry and runs it
/// once: the interpreter's lines, summary and exit code (`coin()` takes the binary's default
/// path, as `weir run`'s does). A test outside the native slice exits 2 naming it, after the
/// tests before it ran; diagnostics exit 1 and build nothing; `--native` excludes `--explore`.
#[test]
fn test_native_runs_each_test() {
    let src = TESTS.replace("#[test]\nfn spins() {\n    loop {}\n}\n\n", "");
    let (code, interpreted) = weir("tests.weir", &src, &["test"]);
    assert_eq!(code, 9, "{interpreted}");
    let (code, native) = weir("tests.weir", &src, &["test", "--native"]);
    assert_eq!((code, native.as_str()), (9, interpreted.as_str()));
    assert!(
        native.starts_with("test backoff_waits_four: ok\ntest halts: FAILED\n"),
        "{native}"
    );
    assert!(
        native.ends_with("test flips: ok\n4 tests: 2 passed, 2 failed\n"),
        "{native}"
    );
    // `--coins` per test: the binary replays the path as its own `--coins` does.
    let flip = ["test", "--coins", "flips=0"];
    let (code, interpreted) = weir("tests.weir", &src, &flip);
    assert_eq!(code, 9, "{interpreted}");
    assert!(
        interpreted.contains("test flips: FAILED\n  outcome: halt \"heads\""),
        "{interpreted}"
    );
    let (code, native) = weir("tests.weir", &src, &[&flip[..], &["--native"]].concat());
    assert_eq!((code, native.as_str()), (9, interpreted.as_str()));
    let (code, out, err) = run("outside.w", NATIVE_OUTSIDE, &["test", "--native"]);
    assert_eq!((code, out.as_str()), (2, "test ok: ok\n"), "{err}");
    assert!(
        err.starts_with("test deep: outside the native slice: "),
        "{err}"
    );
    let (code, out, err) = run(
        "pub.weir",
        "#[test]\npub fn t() {}\n",
        &["test", "--native"],
    );
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test t: not run: it has an error: S-Test at pub.weir:1:1\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    let (code, _, err) = run(
        "ok.weir",
        "#[test]\nfn ok() {}\n",
        &["test", "--native", "--explore"],
    );
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("`--explore` and `--native` exclude each other"),
        "{err}"
    );
}

/// A dependency package in `dir`: its manifest and one module, blessed as a library so its
/// committed `.iface` is what its consumers read.
fn dep_package(dir: &Path, manifest: &str, module: (&str, &str)) {
    write_tree(dir, &[("weir.pkg", manifest), module]);
    let (code, _, err) = weir_in(dir, &["interface", "--bless", module.0]);
    assert_eq!(code, 0, "{err}");
}

const DEP_AREA: &str = "pub fn square(side: Int) -> Int with Panic {\n    side * side\n}\n";

/// A path from `std` or from a dependency's name loads the module its leading segments name with
/// no `use` (decision 10090; issue 4). From either, a path reaching no module says the root has
/// none so named, and any other out-of-scope module names its `use`, std's where std has one; a
/// rooted path in a file that also declares or imports the root's name is ambiguous, at its first
/// segment (decision 10091).
#[test]
fn rooted_paths_load_their_module() {
    let src = "fn main() -> usize with Env {\n    std::env::args_len()\n}\n";
    let (code, out, err) = run("env.weir", src, &["check", "--format", "short"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    let src = "fn main() -> usize with Env {\n    std::envv::args_len() +% std::f() +% env::args_len()\n}\n";
    let (code, _, err) = run("names.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "names.weir:2:5: error[S-Name]: the standard library has no module `std::envv`\n\
         names.weir:2:30: error[S-Name]: `std` names the standard library, whose items are each in one of its modules (`std::<module>::<item>`)\n\
         names.weir:2:42: error[S-Name]: no module `env` is in scope here (`use std::env;` brings it in, or write `std::env::…`)\n"
    );
    let dir = Scratch::new("rooted-ambiguous");
    let main = "use util::{std};\n\nfn main() -> usize with Env {\n    std::env::args_len()\n}\n";
    write_tree(
        dir.path(),
        &[
            ("main.weir", main),
            ("util.weir", "pub fn std() -> Int {\n    0\n}\n"),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:4:5: error[S-Name]: `std` is ambiguous: this path starts at the standard library, and this module also imports an item `std`; rename that one\n"
    );
    // Only `std` and a dependency's name are roots: a path into the package's own module tree
    // still needs its `use` (rooted_paths' `is_root`).
    let dir = Scratch::new("rooted-own");
    let main = "fn main() -> Int {\n    util::sub::seven()\n}\n";
    write_tree(
        dir.path(),
        &[
            ("main.weir", main),
            ("util/sub.weir", "pub fn seven() -> Int {\n    7\n}\n"),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:2:5: error[S-Name]: no module `util::sub` is in scope here (`use util::sub;` brings it in)\n"
    );

    let dir = Scratch::new("rooted-deps");
    dep_package(
        &dir.join("geometry"),
        "package geometry\n",
        ("area.weir", DEP_AREA),
    );
    let shop = dir.join("shop");
    let manifest = "package shop\ndep geo path ../geometry with { Panic }\n";
    let main = "fn main() -> Int with Panic {\n    geo::area::square(3)\n}\n";
    write_tree(&shop, &[("weir.pkg", manifest), ("main.weir", main)]);
    let (code, out, err) = weir_in(&shop, &["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 9\ntrace: \n"),
        "{err}"
    );
    let main = "fn geo() -> Int {\n    0\n}\n\nfn main() -> Int with Panic {\n    geo::area::square(3) +% geo::nope::f()\n}\n";
    std::fs::write(shop.join("main.weir"), main).expect("write");
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:6:5: error[S-Name]: `geo` is ambiguous: this path starts at dependency `geo`, and this module also declares an item `geo`; rename that one\n\
         main.weir:6:29: error[S-Name]: dependency `geo` has no module `geo::nope`\n"
    );
    // A path into an unfetched dependency, which has no files to look in, is its first
    // module's `use`'s S-Module (`Loading::rooted`).
    let manifest = "package shop\ndep units git https://example.invalid/units rev 0123456789abcdef0123456789abcdef01234567 with { Panic }\n";
    let main = "fn main() -> Int with Panic {\n    units::convert::cm(2)\n}\n";
    write_tree(&shop, &[("weir.pkg", manifest), ("main.weir", main)]);
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:2:5: error[S-Module]: cannot load module `units::convert`: dependency `units` is not fetched; run `weir fetch`\n"
    );
}

/// The same host files under `weir explore`'s overlay (`tests/cli/overlay_links.w`), which
/// follows links as `beneath` does: a chain of 40 links resolves, one of 41 is `ELOOP`; a
/// 100 000-byte file loaded from the snapshot counts its bytes against the run's memory once
/// (one byte read, no memory limit).
#[cfg(unix)]
#[test]
fn explore_follows_host_links_and_loads_host_files_through_the_overlay() {
    use std::os::unix::fs::symlink;
    let dir = Scratch::new("cli-overlay-links");
    std::fs::write(dir.join("f"), "f").expect("write f");
    std::fs::write(dir.join("big"), vec![0u8; 100_000]).expect("write big");
    for i in 0..40 {
        let to = if i < 39 {
            format!("c{}", i + 1)
        } else {
            "f".into()
        };
        symlink(to, dir.join(format!("c{i}"))).expect("link");
    }
    symlink("c0", dir.join("x")).expect("link x");
    std::fs::copy(
        Path::new(ROOT).join("tests/cli/overlay_links.w"),
        dir.join("overlay_links.w"),
    )
    .expect("copy");
    let (code, out, err) = weir_in(dir.path(), &["explore", "overlay_links.w"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 1 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  value 41: 1 paths\n"
        ),
        "{err}"
    );
}

/// The search path of a test is `bin` in the host's directory it runs in, as the overlay shows it
/// (`tests/cli/search_path.weir`): a program the test puts there runs and stays there, one of the
/// host's is found and is `ENOEXEC`, for what it does would be done to the host.
#[cfg(target_os = "linux")]
#[test]
fn a_test_finds_programs_in_the_overlays_bin() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Scratch::new("cli-search-path");
    let bin = dir.join("bin");
    std::fs::create_dir(&bin).expect("a directory");
    for (name, mode) in [("real", 0o755), ("data", 0o644)] {
        std::fs::write(bin.join(name), "#!/bin/sh\ntouch ran\n").expect("write a program");
        std::fs::set_permissions(bin.join(name), PermissionsExt::from_mode(mode))
            .expect("its mode");
    }
    let program = Path::new(ROOT).join("tests/cli/search_path.weir");
    std::fs::copy(program, dir.join("search_path.weir")).expect("copy");
    for args in [&["test"][..], &["test", "--explore"]] {
        let args = [args, &["search_path.weir"]].concat();
        let (code, out, err) = weir_in(dir.path(), &args);
        assert_eq!(code, 0, "{args:?}: {out}{err}");
        assert!(out.ends_with("2 tests: 2 passed, 0 failed\n"), "{out}");
    }
    assert!(!dir.join("ran").exists() && !bin.join("mine").exists());
}

/// Decision 9462 (systems.md §18.4): `WEIR_CPU` names the features the interpreter's root `Cpu`
/// answers present, every one when unset, in `weir run`, `explore` and `test` alike, so a test
/// reaches both branches of a feature test; a feature handler installed where the set lacks its
/// feature halts, and a name that is no feature is refused before the run.
#[test]
fn weir_cpu_sets_the_interpreters_features() {
    let dispatch = Path::new(ROOT).join("tests/corpus/accept/A-cpu-feature-dispatch.w");
    let src = "fn main[cpu: Cpu]() -> Int { if cpu.avx2() { 1 } else { 0 } +% if cpu.sse42() { 10 } else { 0 } +% if cpu.avx512() { 100 } else { 0 } +% if cpu.bmi2() { 1000 } else { 0 } }\n";
    let dir = Scratch::new("cli-cpu");
    std::fs::write(dir.join("ask.w"), src).expect("write");
    let wide = "fn main[cpu: Cpu]() -> Int { with t = HasAvx512[cpu]() { 1 } }\n";
    std::fs::write(dir.join("wide.w"), wide).expect("write");
    // The interpreter's one level, `Isa.level()`'s answer for every capability: the widest of
    // `Widest`'s that the set names (systems.md §18.4 "A kernel chosen by level").
    let level = "fn rank[i: Isa]() -> Int { match i.level() { Baseline => 0, X86V2 => 2, X86V3 => 3, X86V4 => 4 } }\nfn main() -> Int { with i = Widest() { rank[i]() } }\n";
    std::fs::write(dir.join("level.w"), level).expect("write");
    let (ask, wide, level) = (dir.join("ask.w"), dir.join("wide.w"), dir.join("level.w"));
    let cases: [(Option<&str>, &Path, &str, &str); 13] = [
        (None, &ask, "run", "outcome: value 1111"),
        (Some("all"), &ask, "run", "outcome: value 1111"),
        (Some("none"), &ask, "run", "outcome: value 0"),
        (Some("avx2"), &ask, "run", "outcome: value 11"),
        (
            Some("avx512, bmi2"),
            &ask,
            "explore",
            "  value 1111: 1 paths",
        ),
        (Some("none"), &dispatch, "run", "outcome: value 24"),
        (Some("avx512"), &wide, "run", "outcome: value 1"),
        (
            Some("avx2,bmi2"),
            &wide,
            "run",
            "outcome: halt \"the CPU lacks `Avx512`\"",
        ),
        (None, &level, "run", "outcome: value 3"),
        (Some("none"), &level, "run", "outcome: value 0"),
        (Some("avx2"), &level, "run", "outcome: value 2"),
        (Some("sse42,bmi2"), &level, "run", "outcome: value 2"),
        (Some("avx512,bmi2"), &level, "run", "outcome: value 3"),
    ];
    for (set, file, cmd, want) in cases {
        let mut c = Command::new(env!("CARGO_BIN_EXE_weir"));
        c.env_remove("WEIR_CPU");
        if let Some(s) = set {
            c.env("WEIR_CPU", s);
        }
        let out = (c.arg(cmd).arg(file))
            .output_within(common::RUN_LIMIT)
            .expect("run weir");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(text.lines().any(|l| l == want), "{set:?} {cmd}: {text}");
    }
    let mut c = Command::new(env!("CARGO_BIN_EXE_weir"));
    let out = (c.env("WEIR_CPU", "avx3").arg("run").arg(&ask))
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    let err = String::from_utf8_lossy(&out.stderr);
    assert_ne!(out.status.code(), Some(0));
    assert!(
        err.contains("`WEIR_CPU` names `avx3`, which is no feature"),
        "{err}"
    );
}

/// A note in a file other than the diagnostic's, here a std module, shows that file's line: the
/// renderer reads every file the program loaded. No reject case puts a note in std, so the note
/// is added to a real diagnostic.
#[test]
fn check_human_format_shows_a_note_in_another_file() {
    use weir::diagnostics::{Layout, Location, Note, Scope};
    let src = "use std::buf::{Buf};\nfn main() { let b: Buf<Int> = 1; }\n";
    let opts = weir::cli::Command::Check { explain: None }.load_options(false);
    let an = Analysis::load("main.weir", src, &weir::surface::NoFiles, opts);
    let sm = an.sources();
    let buf = (sm.files())
        .find(|&f| sm.name(f).ends_with("/buf.weir"))
        .expect("std::buf is loaded");
    let text = sm.text(buf).expect("std::buf's text");
    let (k, line) = (text.lines().enumerate())
        .find(|(_, l)| l.starts_with("pub struct Buf<"))
        .expect("`Buf`'s declaration");
    let at = |col: u32, end_col: u32| Location {
        file_id: buf,
        file: sm.name(buf).to_string(),
        line: k as u32 + 1,
        col,
        end_line: k as u32 + 1,
        end_col,
    };
    let mut ds = weir::diagnostics::collect(&an, Scope::Check);
    ds.retain(weir::diagnostics::Diagnostic::is_error);
    ds.truncate(1);
    ds[0].notes.push(Note {
        location: at(12, 15),
        message: "`Buf` is declared here".into(),
    });
    let shown = weir::diagnostics::render(&ds, Layout::Human, sm);
    let note = format!(
        "note: `Buf` is declared here\n  --> {}:{}:12\n   |\n{:>2} | {line}\n   |            ^^^\n\n",
        sm.name(buf),
        k + 1,
        k + 1
    );
    assert!(shown.ends_with(&note), "{shown}");
}

/// A limit written where none is taken is `S-Name` with the site's sentence (round r12553's
/// owner rulings), at the limit's name in a row or at `within`: each refusing site's case
/// reports it on each of its lines.
#[test]
fn a_limit_where_none_is_taken_names_the_site() {
    for (name, src, sentence, lines) in [
        (
            "dyn.weir",
            include_str!("surface/reject/S-name-limit-dyn.weir"),
            "a boxed closure's type takes no limit: its row is all a call of it may do (R-Dyn); \
             limit the code that calls it, `within calm { … }`",
            &[4][..],
        ),
        (
            "closure.weir",
            include_str!("surface/reject/S-name-limit-closure.weir"),
            "a closure literal takes no limit: write its body `within calm { … }`, or limit the \
             `fn` type it is passed as, `fn(…) within calm`",
            &[5],
        ),
        (
            "handler.weir",
            include_str!("surface/reject/S-name-limit-handler.weir"),
            "a handler takes no limit: its clauses",
            &[5, 8],
        ),
        (
            "impl.weir",
            include_str!("surface/reject/S-name-limit-trait-impl.weir"),
            "a handler takes no limit: its clauses",
            &[8, 9],
        ),
        (
            "drop.weir",
            include_str!("surface/reject/S-name-limit-drop.weir"),
            "drop glue takes no limit: it",
            &[5, 6],
        ),
        (
            "trait.weir",
            include_str!("surface/reject/S-name-limit-trait-method.weir"),
            "a trait method takes no limit: limit the functions that call it",
            &[6, 7],
        ),
        (
            "extern.weir",
            include_str!("surface/reject/S-name-limit-extern.weir"),
            "an extern's row names effects and takes no limit: limit its callers",
            &[4],
        ),
        (
            "within.weir",
            "limit calm = ground { halt };\n\
             extern \"C\" fn poke(a: Int) -> Int within calm { a }\n\
             fn main() -> Int { 0 }\n",
            "an extern's row names effects and takes no limit: limit its callers",
            &[2],
        ),
    ] {
        let (code, _, err) = run(name, src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{name}: {err}");
        for line in lines {
            let head = format!("{name}:{line}:");
            assert!(
                err.lines().any(|l| l.starts_with(&head)
                    && l.contains("error[S-Name]")
                    && l.contains(sentence)),
                "{name}:{line}: {err}"
            );
        }
    }
}

/// A `no_run` block importing a file with an error fails, saying so first; a block with an
/// error of its own shows it first, and the imported one after the line that says so.
#[test]
fn doc_test_no_run_fails_on_an_imported_error() {
    let dir = Scratch::new("doc-no-run-import");
    let helper = "pub fn fine() -> Int {\n    1\n}\n\nfn bad() -> Int {\n    1 + true\n}\n";
    let src = "/// Calls `fine`.\n\
               ///\n\
               /// ```weir no_run\n\
               /// use helper::{fine};\n\
               ///\n\
               /// fn main() -> Int {\n\
               ///     fine()\n\
               /// }\n\
               /// ```\n\
               pub fn f() {}\n";
    std::fs::write(dir.join("helper.weir"), helper).expect("write helper");
    std::fs::write(dir.join("nr.weir"), src).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["test", "--format", "short", "nr.weir"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc nr::f (nr.weir:3): FAILED\n  a file it imports has errors:\n  \
             helper.weir:6:9: error[W-Type]"
        ),
        "{out}"
    );
    let both = "/// Calls `fine` wrongly.\n\
                ///\n\
                /// ```weir no_run\n\
                /// use helper::{fine};\n\
                ///\n\
                /// fn main() -> Int {\n\
                ///     fine() + true\n\
                /// }\n\
                /// ```\n\
                pub fn g() {}\n";
    std::fs::write(dir.join("nb.weir"), both).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["test", "--format", "short", "nb.weir"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc nb::g (nb.weir:3): FAILED\n  nb.weir:7:18: error[W-Type]: expected `Int`, \
             found `Bool`\n"
        ),
        "{out}"
    );
    assert!(
        out.contains("\n  a file it imports has errors:\n  helper.weir:6:9: error[W-Type]"),
        "{out}"
    );
}
