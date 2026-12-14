//! `weir build --cost-report[=json]` (docs/commands.md "weir build"): the own facts of the units
//! the program's own files declare, against goldens over three programs (a blocking one with
//! bounded buffers, an evented server whose units suspend in frames, a user `Alloc` handler);
//! the IR unchanged by the flag; the JSON form carrying the text's numbers; the `allocates`
//! verdict of a function that allocates nothing until a `Buf::push` is added, of a performer
//! whose drive-run clause allocates, and of a call of a linked extern; and the instance count
//! of a std method. A module of tests/cli.rs.

use std::path::Path;

use weir::json::Json;

use super::common::{Scratch, blessing};
use super::{ROOT, weir_in};

/// The programs and their goldens: wc's one blocking loop over bounded buffers, the evented
/// server's suspending frames, and allocation sites resolved to a user handler.
const PROGRAMS: [(&str, &str); 3] = [
    ("examples/wc.weir", "tests/cli/cost-report-wc.txt"),
    (
        "examples/http/evented.weir",
        "tests/cli/cost-report-evented.txt",
    ),
    (
        "tests/cli/cost-report-alloc.weir",
        "tests/cli/cost-report-alloc.txt",
    ),
];

/// Programs whose IR the flag must leave alone beside `PROGRAMS`: lowering notes a pool's
/// `alloc`, a `par` branch waiting for a slot and an arena's `alloc` there, which those never
/// reach.
const MORE_IR_PROGRAMS: [&str; 3] = [
    "tests/native/queued_pool_release_glue.w",
    "tests/native/par_big_frames.w",
    "tests/native/callback_effects_distinct.weir",
];

/// The keys of a golden's lines after a unit's name: its own facts, which no change to another
/// unit moves (frames are checked by property, `tests/native.rs`
/// `cost_report_frames_are_the_ir_frames`).
const GOLDEN_KEYS: [&str; 8] = [
    "kind:",
    "allocates:",
    "allocs:",
    "alloc:",
    "bounds:",
    "bounds-check:",
    "copies:",
    "copy:",
];

/// `weir build --emit-llvm -o <scratch>/<ll> <flags> <program>` run at the repository's root:
/// (exit code, stdout, the IR written).
fn build(dir: &Path, program: &str, ll: &str, flags: &[&str]) -> (i32, String, String) {
    let out = dir.join(ll);
    let out = out.to_str().expect("a UTF-8 path");
    let mut args = vec!["build", "--emit-llvm", "-o", out];
    args.extend(flags);
    args.push(program);
    let (code, stdout, err) = weir_in(Path::new(ROOT), &args);
    assert_eq!(code, 0, "{program}: {err}");
    let ir = std::fs::read_to_string(out).expect("the IR");
    (code, stdout, ir)
}

/// The report's JSON form, parsed.
fn json(dir: &Path, program: &str) -> Json {
    let (_, out, _) = build(dir, program, "j.ll", &["--cost-report=json"]);
    Json::parse(&out).unwrap_or_else(|e| panic!("{program}: {e}: {out}"))
}

/// The units of `report` declared in the program's own files (not std's or the prelude's,
/// whose names start `<`), by name.
fn own_units(report: &Json) -> Vec<&Json> {
    (report
        .get("functions")
        .and_then(Json::as_arr)
        .expect("functions")
        .iter())
    .filter(|f| {
        (f.get("at")
            .and_then(|a| a.get("file"))
            .and_then(Json::as_str))
        .is_some_and(|file| !file.starts_with('<'))
    })
    .collect()
}

/// The lines of text report `text` about a unit named in `names`: its first line and those
/// starting with its name and one of `keys`.
fn lines_of<'t>(text: &'t str, names: &[&str], keys: &[&str]) -> Vec<&'t str> {
    (text.lines())
        .filter(|l| {
            names.iter().any(|n| {
                l.strip_prefix(n).is_some_and(|rest| {
                    rest.starts_with(": ")
                        || (rest.strip_prefix(' '))
                            .is_some_and(|r| keys.iter().any(|k| r.starts_with(k)))
                })
            })
        })
        .collect()
}

/// `line` with the line number of each std or prelude site (`<std>/net.weir:392`) cut, which
/// another change to std moves.
fn without_std_lines(line: &str) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(i) = rest.find('<') {
        let (head, tail) = rest.split_at(i);
        out.push_str(head);
        let end =
            (tail.find(|c: char| c.is_whitespace() || c == ',' || c == ')')).unwrap_or(tail.len());
        let path = &tail[..end];
        out.push_str(match path.rsplit_once(':') {
            Some((p, n)) if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => p,
            _ => path,
        });
        rest = &tail[end..];
    }
    out.push_str(rest);
    out
}

/// The text report of program `src`, written to a scratch directory as `p.weir`.
fn report_of(src: &str) -> String {
    let dir = Scratch::new("cost-report-src");
    std::fs::write(dir.join("p.weir"), src).expect("write the program");
    let out = dir.join("p.ll");
    let args = [
        "build",
        "--emit-llvm",
        "-o",
        out.to_str().expect("UTF-8"),
        "--cost-report",
        "p.weir",
    ];
    let (code, text, err) = weir_in(dir.path(), &args);
    assert_eq!(code, 0, "{err}");
    text
}

fn name(f: &Json) -> &str {
    f.get("name").and_then(Json::as_str).expect("a name")
}

fn int(j: &Json, key: &str) -> i64 {
    j.get(key)
        .and_then(Json::as_i64)
        .unwrap_or_else(|| panic!("`{key}` in {j}"))
}

/// The own facts of the units each program's own files declare are its golden (`WEIR_BLESS=1`
/// rewrites it): the header, then each unit's first line, kind, verdict, allocation sites,
/// bounds checks and copies, std sites without their line numbers.
#[test]
fn cost_report_goldens() {
    let dir = Scratch::new("cost-report");
    for (program, golden) in PROGRAMS {
        let report = json(dir.path(), program);
        let names: Vec<&str> = own_units(&report).into_iter().map(name).collect();
        let (_, text, _) = build(dir.path(), program, "t.ll", &["--cost-report"]);
        let header = text.lines().next().expect("a header");
        let got = std::iter::once(header)
            .chain(lines_of(&text, &names, &GOLDEN_KEYS))
            .map(|l| without_std_lines(l) + "\n")
            .collect::<String>();
        let at = Path::new(ROOT).join(golden);
        if blessing() {
            std::fs::write(&at, &got).expect("bless the golden");
            continue;
        }
        let want = std::fs::read_to_string(&at).expect("the golden");
        assert_eq!(
            got, want,
            "{program} differs from {golden}; WEIR_BLESS=1 rewrites it"
        );
    }
}

/// The flag changes no IR: each program's `--emit-llvm` output is byte for byte the same with
/// and without either form.
#[test]
fn cost_report_leaves_the_ir_alone() {
    let dir = Scratch::new("cost-report-ir");
    for program in (PROGRAMS.iter().map(|p| p.0)).chain(MORE_IR_PROGRAMS) {
        let (_, _, plain) = build(dir.path(), program, "a.ll", &[]);
        let (_, _, text) = build(dir.path(), program, "b.ll", &["--cost-report"]);
        let (_, _, json) = build(dir.path(), program, "c.ll", &["--cost-report=json"]);
        assert!(plain == text && plain == json, "{program}: the IR differs");
    }
}

/// The JSON form carries the text's numbers: per unit its kind, frame bytes, allocation sites,
/// retained and proved bounds and copies, and the totals.
#[test]
fn cost_report_json_matches_text() {
    let dir = Scratch::new("cost-report-json");
    for (program, _) in PROGRAMS {
        let report = json(dir.path(), program);
        let (_, text, _) = build(dir.path(), program, "t.ll", &["--cost-report"]);
        let units = report
            .get("functions")
            .and_then(Json::as_arr)
            .expect("functions");
        for f in units {
            let n = name(f);
            let kind = f.get("kind").and_then(Json::as_str).expect("a kind");
            let allocs = f
                .get("allocs")
                .and_then(Json::as_arr)
                .expect("allocs")
                .len();
            let bounds = f.get("bounds").expect("bounds");
            let retained: i64 = (bounds
                .get("retained")
                .and_then(Json::as_arr)
                .expect("retained"))
            .iter()
            .map(|r| int(r, "sites"))
            .sum();
            let copies = f
                .get("copies")
                .and_then(Json::as_arr)
                .expect("copies")
                .len();
            let verdict = f.get("allocates").expect("a verdict");
            let allocates = match verdict.get("verdict").and_then(Json::as_str) {
                Some("unknown") => {
                    let why = verdict.get("why").and_then(Json::as_str).expect("a reason");
                    format!("unknown ({why})")
                }
                Some(v) => v.to_string(),
                None => panic!("{program}: no verdict in {f}"),
            };
            let mut want = vec![
                format!("{n} kind: {kind}"),
                format!("{n} allocates: {allocates}"),
                format!("{n} allocs: {allocs}"),
                format!(
                    "{n} bounds: {retained} retained, {} proved",
                    int(bounds, "proved")
                ),
                format!("{n} copies: {copies}"),
            ];
            if let Some(fr) = f.get("frame").filter(|fr| **fr != Json::Null) {
                let (bytes, align) = (int(fr, "bytes"), int(fr, "align"));
                want.push(format!("{n} frame: {bytes} bytes, align {align}"));
            }
            for w in want {
                assert!(text.lines().any(|l| l == w), "{program}: no line `{w}`");
            }
        }
        let t = report.get("totals").expect("totals");
        let plural = |k: i64, noun: &str| match k {
            1 => format!("1 {noun}"),
            _ => format!("{k} {noun}s"),
        };
        let totals = format!(
            "totals: {}, {} suspending, {}, {} retained bounds checks, {} proved, {}",
            plural(int(t, "instances"), "instance"),
            int(t, "suspending"),
            plural(int(t, "alloc_sites"), "allocation site"),
            int(t, "retained_checks"),
            int(t, "proved_checks"),
            plural(int(t, "copies"), "block move"),
        );
        assert_eq!(text.lines().last(), Some(&totals[..]), "{program}");
        assert_eq!(units.len() as i64, int(t, "instances"), "{program}");
    }
}

/// A function that allocates nothing says so, and reaches nothing that does; a `Buf::push` in
/// it leaves its own count at 0 (the push is a call) and turns its verdict to `yes`, the
/// buffer's sites, each resolved to the user handler it runs under, being reached.
#[test]
fn cost_report_names_a_function_that_allocates_nothing() {
    let src = std::fs::read_to_string(Path::new(ROOT).join(PROGRAMS[2].0)).expect("the program");
    let before = report_of(&src);
    for line in [
        "sum allocates: no",
        "sum allocs: 0",
        "sum allocs-reached: 0 sites",
        "sum bounds: 0 retained, 1 proved",
        "at bounds: 1 retained, 0 proved",
        "at bounds-check: p.weir:31 (1 site)",
    ] {
        assert!(
            before.lines().any(|l| l == line),
            "no `{line}` in\n{before}"
        );
    }
    assert!(
        (before.lines())
            .any(|l| l.ends_with(" by handler `Count[Alloc]`") && l.contains(" alloc: alloc at ")),
        "no allocation resolved to `Count`:\n{before}"
    );
    let pushed = src
        .replace(
            "fn sum(xs: &[u8]) -> u64 {\n    let s = 0u64;",
            "fn sum(xs: &[u8]) -> u64 with Alloc {\n    let s = 0u64;\n    let b: Buf<u8> = Buf::new();\n    b.push(1);",
        );
    assert_ne!(pushed, src, "the edit applies");
    let after = report_of(&pushed);
    for line in ["sum allocs: 0", "sum allocates: yes"] {
        assert!(after.lines().any(|l| l == line), "no `{line}` in\n{after}");
    }
    let reached = (after.lines())
        .find_map(|l| l.strip_prefix("sum allocs-reached: "))
        .expect("a reached line");
    assert_ne!(reached, "0 sites", "{after}");
}

/// A performer whose op's `once` clause resumes it before returning runs that clause in the
/// handler's drive, past a suspension rather than a call; the clause's push is still what the
/// performer reaches, so its verdict is `yes`, never `no`.
#[test]
fn cost_report_follows_a_suspending_perform_to_its_clause() {
    let text = report_of(ONCE_CLAUSE_PUSHES);
    for line in [
        "hot kind: suspending",
        "Keep.note kind: drive clause",
        "hot allocs: 0",
        "hot allocates: yes",
    ] {
        assert!(text.lines().any(|l| l == line), "no `{line}` in\n{text}");
    }
}

const ONCE_CLAUSE_PUSHES: &str = "use std::buf::{Buf};

effect Note {
    once fn note(x: u8);
}

handler Keep<r>(out: &mut Buf<u8> in r) for Note with Alloc in r {
    once fn note(x) cont k {
        self.out.push(x);
        let r = resume k(());
        r
    }
}

fn hot(n: u8) with Note {
    for i in 0..n {
        note(i)
    }
}

fn main() -> usize with Alloc {
    let b: Buf<u8> = Buf::new();
    with Keep(&mut b) {
        hot(4)
    };
    b.len()
}
";

/// A call of a linked extern may do anything, so a function making one, and its callers, are
/// `unknown`, naming the C function and the unit calling it.
#[test]
fn cost_report_extern_call_is_unknown() {
    let text = report_of(
        "extern \"C\" fn labs(x: i64) -> i64 with {} link \"labs\" {
    if x < 0 { 0 -% x } else { x }
}

fn hot(x: i64) -> i64 {
    labs(x)
}

fn main() -> i64 {
    hot(-3)
}
",
    );
    for line in [
        "hot allocates: unknown (extern `labs`, called in `hot`)",
        "main allocates: unknown (extern `labs`, called in `hot`)",
    ] {
        assert!(text.lines().any(|l| l == line), "no `{line}` in\n{text}");
    }
}

/// A std method instantiated at two element types is two instances of one item, which each
/// instance's `instances` line counts: renamed items are looked up by their Core W name.
#[test]
fn cost_report_counts_instances_of_a_std_method() {
    let text = report_of(
        "use std::buf::{Buf};

fn main() -> usize with Alloc {
    let a: Buf<u8> = Buf::new();
    a.push(1);
    let b: Buf<u64> = Buf::new();
    b.push(2);
    a.len() +% b.len()
}
",
    );
    let counts: Vec<&str> = (text.lines())
        .filter(|l| l.starts_with("std::buf::Buf::push#") && l.contains(" instances: "))
        .collect();
    let want =
        " instances: 2 of `std::buf::Buf::push`, at most 1 under one choice of type arguments";
    assert_eq!(counts.len(), 2, "{text}");
    assert!(counts.iter().all(|l| l.ends_with(want)), "{counts:?}");
}

/// With `--emit-llvm` the IR is on stdout without `-o`, which the report would share: refused.
#[test]
fn cost_report_with_emit_llvm_needs_o() {
    let (code, _, err) = super::run(
        "m.weir",
        "fn main() -> Int { 0 }\n",
        &["build", "--emit-llvm", "--cost-report"],
    );
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("`--cost-report` prints on stdout"), "{err}");
}
