//! The self-hosted Core W front end (`selfhost/`, docs/research/selfhost.md) against the Rust one,
//! over every `.w` file of `tests/corpus` and the elaboration of every program of `examples/`,
//! `wgrep/` and `selfhost/`, case-parallel (`common::par_map`). It builds the Weir lexer and the
//! round trip natively, the round trip also from its own Core W, and runs a sample of each
//! interpreted.
//!
//! No landing runs it (`test = false` in Cargo.toml): syntax the Rust front end gains leaves the
//! Weir one behind until someone ports it, and that must not hold a landing. `just background`
//! runs it on master and lists its `DRIFT <file>: <first difference>` lines in its report.
//!
//! The lexer's oracle is src/syntax/lex.rs itself. Its `lex` and `Tok` are private to
//! `weir::syntax`, so this suite compiles that file into a module of its own (`corew::lex`), with
//! the library's public syntax types for its `super::*`: the same code, no change to src/.
//! Both sides print a token per line, `<kind> <lo> <hi> <value>`, or one `error <lo> <hi> <message>`
//! line for a source that does not lex.

mod common;

use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use common::{Scratch, par_map};
use weir::Analysis;
use weir::syntax::{EffectDecl, FileId, Program, Ty};

#[allow(dead_code, unused_imports)]
#[path = "../src/syntax"]
mod corew {
    pub use weir::syntax::*;
    mod lex;

    use lex::{Tok, encode_bytes, encode_str, lex};

    /// What `selfhost/lex.weir` prints for `src`, from the Rust lexer.
    pub fn rust_tokens(src: &str) -> String {
        use std::fmt::Write;
        let toks = match lex(src, FileId::ENTRY) {
            Ok(t) => t,
            Err(e) => return format!("error {} {} {}\n", e.span.lo, e.span.hi, e.msg),
        };
        let mut out = String::new();
        for (t, s) in toks {
            let (kind, value) = match t {
                Tok::Ident(n) => ("ident", n),
                Tok::Raw(n) => ("raw", n),
                Tok::Str(v) => ("str", encode_str(&v)),
                Tok::ByteStr(v) => ("bytes", encode_bytes(&v)),
                Tok::Int(n) => ("int", n.to_string()),
                Tok::IntLit(u, ty) => ("intlit", format!("{u}{}", ty.map_or("", |t| t.name()))),
                Tok::Char(c) => ("char", u32::from(c).to_string()),
                Tok::FloatLit(d, ty) => ("float", format!("{d}{}", ty.map_or("", |t| t.name()))),
                Tok::Sym(y) => ("sym", y.text().to_string()),
                Tok::Label(l) => ("label", l),
                Tok::Hole(h) => ("hole", h),
                Tok::Eof => {
                    _ = writeln!(out, "eof {} {}", s.lo, s.hi);
                    continue;
                }
            };
            _ = writeln!(out, "{kind} {} {} {value}", s.lo, s.hi);
        }
        out
    }
}

use corew::rust_tokens;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// Every `.w` file under `tests/corpus`, sorted, relative to the repository root.
fn corpus_files() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(dir).expect("read corpus dir") {
            let p = e.expect("entry").path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "w") {
                out.push(p.strip_prefix(root()).expect("under root").to_path_buf());
            }
        }
    }
    let mut out = Vec::new();
    walk(&root().join("tests/corpus"), &mut out);
    out.sort();
    out
}

/// The first line where `got` and `want` differ, for a failure message.
fn first_diff(got: &str, want: &str) -> String {
    let (g, w): (Vec<_>, Vec<_>) = (got.lines().collect(), want.lines().collect());
    let i = (0..g.len().max(w.len()))
        .find(|&i| g.get(i) != w.get(i))
        .unwrap_or(0);
    format!(
        "line {}: selfhost {:?}, rust {:?}",
        i + 1,
        g.get(i).copied().unwrap_or("<end>"),
        w.get(i).copied().unwrap_or("<end>")
    )
}

/// Fails when `drift` holds a file: each on a line `DRIFT <file>: <first difference>`, which
/// `just background`'s report quotes.
fn no_drift(what: &str, of: usize, drift: &[(String, String)]) {
    for (f, why) in drift {
        eprintln!("DRIFT {f}: {why}");
    }
    assert!(
        drift.is_empty(),
        "{} of {of} files {what} (the DRIFT lines above)",
        drift.len()
    );
}

/// Compares `run(file)` with the Rust lexer's tokens over `files`; fails naming each mismatch.
fn compare(files: &[PathBuf], run: impl Fn(&Path) -> String + Sync) {
    let bad: Vec<(String, String)> = par_map(files, |f| {
        let src = std::fs::read_to_string(root().join(f)).expect("corpus file is UTF-8");
        let got = run(f);
        let want = rust_tokens(&src);
        (got != want).then(|| (f.display().to_string(), first_diff(&got, &want)))
    })
    .into_iter()
    .flatten()
    .collect();
    no_drift("lex differently", files.len(), &bad);
}

/// `weir <args>` at the repository root, its stdout; fails with its output when it fails.
fn weir(args: &[&str]) -> Vec<u8> {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .args(args)
        .output()
        .expect("run weir");
    assert!(
        out.status.success(),
        "weir {} failed:\n{}{}",
        args.join(" "),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

/// `weir build -O <src>` into `dir` as `name`, the executable's path.
fn build(dir: &Scratch, src: &str, name: &str) -> PathBuf {
    let exe = dir.join(name);
    weir(&["build", "-O", src, "-o", exe.to_str().expect("UTF-8 path")]);
    exe
}

/// `weir build -O selfhost/<main>.weir` into `dir`, the executable's path.
fn build_native(dir: &Scratch, main: &str) -> PathBuf {
    build(dir, &format!("selfhost/{main}.weir"), main)
}

/// The native lexer (`weir build -O selfhost/lex.weir`) prints the Rust lexer's tokens for every
/// corpus file.
#[test]
fn native_lexer_matches_on_every_corpus_file() {
    let dir = Scratch::new("selfhost");
    let exe = build_native(&dir, "lex");
    let files = corpus_files();
    assert!(files.len() > 6000, "only {} corpus files", files.len());
    compare(&files, |f| {
        let out = Command::new(&exe)
            .current_dir(root())
            .arg(f)
            .output()
            .expect("run the native lexer");
        assert!(
            out.status.success(),
            "{}: lexer exit {}",
            f.display(),
            out.status
        );
        String::from_utf8(out.stdout).expect("UTF-8 tokens")
    });
}

/// Under `weir run` the lexer prints the same, on every 150th corpus file: the interpreter
/// lexes a few kilobytes a second (docs/research/selfhost.md), so the whole corpus is the
/// native test's.
#[test]
fn interpreted_lexer_matches_on_a_sample() {
    let files: Vec<PathBuf> = corpus_files().into_iter().step_by(150).collect();
    compare(&files, |f| {
        let out = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(root())
            .args(["run", "--max-fuel", "1000000000", "selfhost/lex.weir", "--"])
            .arg(f)
            .output()
            .expect("run weir run");
        let text = String::from_utf8(out.stdout).expect("UTF-8 tokens");
        // `weir run` follows the program's output with its outcome and trace lines.
        let at = text
            .rfind("outcome: ")
            .unwrap_or_else(|| panic!("{}: no outcome line in {text:?}", f.display()));
        assert!(
            text[at..].starts_with("outcome: exit 0\n"),
            "{}: {}",
            f.display(),
            &text[at..]
        );
        text[..at].to_string()
    });
}

#[test]
fn buffered_diagnostics_under_fallible_allocation() {
    weir(&["test", "selfhost/keep.weir"]);
}

/// The corpus files whose round trip is known to differ, one a line, sorted, each
/// `<path>: <first difference>`; a line starting with `#` is a comment.
const KNOWN_LIST: &str = "selfhost/roundtrip.known";
const KNOWN_HEADER: &str = "\
# The corpus files selfhost/roundtrip.weir does not print as `weir elaborate` does, or does not
# refuse as it does, each with its first difference. Any other file that differs fails
# tests/selfhost.rs, and so does a listed one that agrees; WEIR_BLESS=1 rewrites this list.
";

/// The files the round trip also runs interpreted, one path per line: `selfhost/roundtrip.sample`.
const SAMPLE_LIST: &str = "selfhost/roundtrip.sample";

/// What `selfhost/roundtrip.weir` printed for one file, and how it exited.
#[derive(PartialEq, Debug)]
struct Run {
    printed: Vec<u8>,
    code: Option<i32>,
}

fn native_roundtrip(exe: &Path, cwd: &Path, file: &Path) -> Run {
    let out = Command::new(exe)
        .current_dir(cwd)
        .arg(file)
        .output()
        .expect("run the native round trip");
    Run {
        printed: out.stdout,
        code: out.status.code(),
    }
}

/// What the Rust front end makes of a Core W file: the text `weir elaborate` prints, or the byte
/// range and message of the error it refuses it with.
fn rust_front(src: &str) -> Result<String, (u32, u32, String)> {
    let an = Analysis::new("input.w", src);
    match an.program() {
        Ok(prog) => Ok(weir::print::program(prog)),
        Err(e) => {
            let span = e.span();
            let lo = an.sources().offset(span);
            let msg = match e {
                weir::Failure::Parse(e) => e.msg.clone(),
                weir::Failure::Surface(es) => es.first().map_or(String::new(), |e| e.msg.clone()),
            };
            Err((lo, lo + (span.hi - span.lo), msg))
        }
    }
}

/// Where `got` is not the round trip of source `src`: the text the Rust front end prints with
/// exit 0, or its error's line with exit 1.
fn round_trip_diff(got: &Run, src: &str) -> Option<String> {
    let (want, code) = match rust_front(src) {
        Ok(text) => (text, 0),
        Err((lo, hi, msg)) => (format!("error {lo} {hi} {msg}\n"), 1),
    };
    if got.printed == want.as_bytes() && got.code == Some(code) {
        return None;
    }
    let printed = String::from_utf8_lossy(&got.printed);
    Some(format!(
        "exit {:?} for {code}; {}",
        got.code,
        first_diff(&printed, &want)
    ))
}

// Agreement alone misses a bug shared with the Rust front end.
fn grammar_edges(exe: &Path, dir: &Scratch) {
    let file = Path::new("edge.w");
    let input = dir.join(file);
    let run = |src: &[u8]| {
        std::fs::write(&input, src).unwrap();
        native_roundtrip(exe, dir.path(), file)
    };
    let stable = |src: &str| {
        let first = run(src.as_bytes());
        assert_eq!(first.code, Some(0), "{src}: {first:?}");
        assert_eq!(round_trip_diff(&first, src), None, "{src}");
        assert_eq!(run(&first.printed), first, "reparse of {src}");
        String::from_utf8(first.printed).unwrap()
    };
    stable(
        "effect A { } effect X { } effect B : A { } effect C : B + X { } fn main() -> Unit { () }",
    );
    let forward = run(b"effect C : B { } effect B { } fn main() -> Unit { () }");
    assert_eq!(forward.code, Some(1));
    assert!(
        String::from_utf8(forward.printed)
            .unwrap()
            .contains("`B` is not an earlier effect")
    );
    for expr in [
        "{ longer_than_the_indentation }",
        "dyn[c] mut & |x: Int| -> Int { x }",
        "*([a].f)",
        "if ([a]) {} else {}",
        "for i in 0..([a]) {}",
        "for i in 0..=(x > [b]) { [a] }",
        "par[c] i in 0..([a]) {}",
        "match ([a]) {}",
        "match (&x == [b]) {}",
    ] {
        stable(&format!("fn main() -> Unit {{ {expr} }}"));
    }
    let text = stable(
        r#"use std::buf::{Buf as First, Buf as List, Buf::new as make};
fn f() -> First<Int> { let quote = '"'; make<Int>[a]() }
fn main() -> Str {
    let b = b"Buf__std__buf";
    let h = ?Buf__std__buf;
    loop 'Buf__std__buf { break 'Buf__std__buf "\"Buf__std__buf__new\" Buf__std__buf" }
}"#,
    );
    for kept in [
        r#"b"Buf__std__buf""#,
        r#""\"Buf__std__buf__new\" Buf__std__buf""#,
        "fn f() -> List<Int>",
        "make<Int>[a]()",
        "?Buf__std__buf",
        "loop 'Buf__std__buf",
        "break 'Buf__std__buf",
    ] {
        assert!(text.contains(kept), "missing {kept} in {text}");
    }

    for item in [
        "effect Tasks { once op spawn(g: &Group, f: held(g) for<r: region> fn() -> Unit) -> Unit; }",
        "effect Nat { tail op get(n: usize) -> usize terminates ensures result <= n, Ok(x) => x < 3; }",
        "const N: usize = 3; const M: usize = 1; pub const fn f(a: usize, r#type: usize) -> usize \
         requires a <= N - M + 1, -M < a, -3 < a ensures result <= a { a }",
        "const N: usize = 3; \
         fn f(b: &Buf) -> &{b.data[i + N..i + N + 1], b.data[-1..0], b.data[2..4]} Int { b }",
        "fn f(b: Box[_] dyn mut & for<s: region> fn(&Ptr[s] u8) -> Unit) -> Unit { () }",
        "#[inline(never)] pub fn f() -> (fn() -> Unit) within names any { x }",
        "struct S: forget { r#requires: Int, name: Int, }",
        "limit r#names = r#ground + r#edges + r#ensures;",
        "const r#fn: Int = 1;",
        "handler H(r#mut: Int, mut r#mut: Int) for E { tail r#uninit(r#on_abort: Int) { () } }",
        "fn f[c: E row {r#names, names except {r#requires}} inside(r#captures, captures)]() -> Unit { () }",
        "fn f(a: &r#out, b: &out T, c: &r#mut, d: &{a} mut, e: &mut mut) -> r#Slice<r#Group> { () }",
        "fn f(a: r#Atomic[r], b: Atomic, c: r#Array[r], d: r#for<Int>, e: for) -> r#dyn { () }",
        "fn f() -> Unit { r#let = 1; r#let.x; let r#let = let; r#let }",
        "fn f() -> Unit { r#true(1); r#fn[a](); fn(); r#move(1); move; r#type_name<Int>(); type_name(); \
         r#type_name < 1; r#within; within(1); r#if.r#else(2); r#match.x; }",
        "fn f() -> Int { return r#on_abort; (return) on_abort { () }; break 'l r#on_abort; on_abort }",
        "fn f() -> Unit { let u = (p = 1); event((p = q)); &(p = 1); (a = b) = c; (p = 1) on_abort g }",
        "fn f() -> Unit { match (p = 1) { A => (p = 1), B | C => p = 1, } }",
        "fn f() -> Unit { comptime for v in variants<T>() { v.name; v.r#name; v.r#index.name; w.name } }",
        "fn f() -> Unit { g<fn[l: Log {log: tail} row {A}, r: E<fn(Int) -> Int> {op: once}](Int) -> Int>(); \
         g<&mut {v[i]} Int, fn() -> Unit within names only {A} ground except {halt} edges {A}>(); \
         if a < portable { () } else { x > (1) }; if a < ground { () } else { x > (1) } }",
        "fn f() -> S { S { [g]: (x = g.r#name) } }",
        "const N: Int = 1; fn f() -> a { if a { x: 1 } {} else {}; r#match { r#uninit: N }; N { x: 1 }; a { _0: 1 } }",
        "fn f() -> Unit { comptime match &x { [r#requires](p) => r#requires.name } }",
        "use std::buf::{Buf::new as r#copy, Buf::push as add_to}; \
         struct S: forget copy { } fn f() -> Unit { r#copy(); copy(); add_to(); r#add_to() }",
        "use std::buf::{Buf as inline, Buf::new as never}; #[inline(never)] fn f(a: inline) -> Unit { never() }",
    ] {
        stable(item);
    }
    // The first error, each at its own place.
    for bad in [
        "bound X = names any;",
        "fn f() -> Int with X { 1 }",
        "fn f() -> fn() -> Int within A within B { 1 }",
        "fn f(g: fn() -> Int env A) -> Int { 1 }",
        "fn f(a: Bytes) -> Int { 1 }",
        "fn f(a: Bytes[N]) -> Int { 1 }",
        "fn f(a: &Slice[r] u8) -> Int { 1 }",
        "fn f() -> Int requires 1 + 2 < x { 1 }",
        "fn f() -> Int requires x + y < 2 { 1 }",
        "fn f(ensures: Int) -> Int { 1 }",
        "#[inline] #[inline(always)] fn f() -> Int { 1 }",
        "#[inline] #[test] enum E: forget { }",
        "#[inline(never)] pub extern \"C\" fn f() -> Int { 1 }",
        "#[inline] ",
        "#[inline(sometimes)] fn f() -> Int { 1 }",
        "pub #[test] fn f() -> Int { 1 }",
        "handler H for E { #[test] tail op() { () } }",
        "handler H for E { #[inline] finally { () } }",
        "handler H for E { #[inline] }",
        "struct r#Slice: forget { }",
        "fn f<T: r#copy>() -> Int { 1 }",
        "fn f[c: E r#any]() -> Int { 1 }",
        "fn f() -> Int { event(p = 1) }",
        "fn f() -> Int { b\"\t\" }",
        "fn f() -> Int { b\"é\" }",
        "fn f() b\"\\x41\\x01\" { 1 }",
        "fn f() '\\x41' { 1 }",
        "fn f() r#if { 1 }",
        "fn f() -> Int { r#1 }",
        "use std::buf::{Buf}; fn f() Buf { 1 }",
        "use std::string::{Display}; effect E : Display { }",
    ] {
        let run = run(bad.as_bytes());
        assert_eq!(run.code, Some(1), "{bad}: {run:?}");
        assert_eq!(round_trip_diff(&run, bad), None, "{bad}");
    }

    let limit = weir::syntax::MAX_NESTING as usize;
    // The function block and its tail expression already occupy two levels.
    for expr in [
        format!("1{}", " +% 1".repeat(limit - 2)),
        format!("{}x", "&".repeat(limit - 2)),
        format!("x{}", ".f".repeat(limit - 2)),
        format!("{}{{}}", "if true {} else ".repeat(limit - 2)),
    ] {
        stable(&format!("fn main() -> Int {{ {expr} }}"));
    }
    let prefix = "fn main() -> Int { ";
    for (operand, reason) in [
        (
            "dyn[b] |x: Int| -> Int { x }",
            "`dyn[c]` boxes a closure literal",
        ),
        ("dyn[b] mut & (", "expected expression"),
    ] {
        let got = run(format!("{prefix}dyn[a] {operand} }}").as_bytes());
        assert_eq!(got.code, Some(1));
        let message = String::from_utf8(got.printed).unwrap();
        assert!(message.contains(reason), "{message}");
    }
    for (part, count, token) in [("dyn[c] ", 30_000, "dyn"), ("&", limit - 1, "x")] {
        let src = format!("{prefix}{}x }}", part.repeat(count));
        let got = run(src.as_bytes());
        let lo = prefix.len() + (limit - 1) * part.len();
        let hi = lo + token.len();
        assert_eq!(got.code, Some(1), "{part}: {got:?}");
        assert_eq!(
            String::from_utf8(got.printed).unwrap(),
            format!("error {lo} {hi} nesting too deep: more than {limit} levels\n")
        );
    }
}

/// The lines of a list file under the repository root, its comments and blank lines left out.
fn list(path: &str) -> Vec<String> {
    let text = std::fs::read_to_string(root().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
    (text.lines())
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_string)
        .collect()
}

/// What fails the round trip, given the files that differ, each with its first difference, and
/// the `known` paths: a file that differs and is not known, and a known one that agrees or is no
/// corpus file, so the list says exactly what is behind.
fn drift(differ: &BTreeMap<String, String>, known: &[&str]) -> Vec<(String, String)> {
    let listed: HashSet<&str> = known.iter().copied().collect();
    let new = (differ.iter())
        .filter(|(f, _)| !listed.contains(f.as_str()))
        .map(|(f, why)| (f.clone(), why.clone()));
    let stale = (known.iter())
        .filter(|f| !differ.contains_key(**f))
        .map(|f| {
            let why = format!("listed in {KNOWN_LIST}, but it does not differ: remove its line");
            (f.to_string(), why)
        });
    new.chain(stale).collect()
}

#[test]
fn drift_is_what_the_known_list_does_not_say() {
    let differ: BTreeMap<String, String> = [("a.w", "line 1"), ("b.w", "line 2")]
        .map(|(f, why)| (f.to_string(), why.to_string()))
        .into();
    assert_eq!(drift(&differ, &["a.w", "b.w"]), []);
    let files = |known: &[&str]| -> Vec<String> {
        drift(&differ, known).into_iter().map(|(f, _)| f).collect()
    };
    assert_eq!(files(&["b.w"]), ["a.w"]);
    assert_eq!(files(&["a.w", "agrees.w", "b.w"]), ["agrees.w"]);
}

/// The native round trip (`weir build -O selfhost/roundtrip.weir`) prints byte for byte what
/// `weir elaborate` prints for every corpus `.w` file, and refuses each file it refuses at the
/// same bytes with the same message, but the files of `selfhost/roundtrip.known` (`drift`). The
/// same build then checks `weir run` against itself on `selfhost/roundtrip.sample`
/// (`interpreted_disagreements`).
#[test]
fn every_corpus_file_round_trips() {
    let dir = Scratch::new("selfhost-rt");
    let exe = build_native(&dir, "roundtrip");
    let files: Vec<String> = (corpus_files().iter())
        .map(|f| f.display().to_string())
        .collect();
    assert!(files.len() > 6000, "only {} corpus files", files.len());
    let differ: BTreeMap<String, String> = par_map(&files, |f| {
        let src = std::fs::read_to_string(root().join(f)).expect("corpus file is UTF-8");
        let run = native_roundtrip(&exe, root(), Path::new(f));
        round_trip_diff(&run, &src).map(|why| (f.clone(), why))
    })
    .into_iter()
    .flatten()
    .collect();
    if std::env::var_os("WEIR_BLESS").is_some() {
        let mut text = KNOWN_HEADER.to_string();
        for (f, why) in &differ {
            _ = writeln!(text, "{f}: {}", why.replace('\n', " "));
        }
        std::fs::write(root().join(KNOWN_LIST), text).expect("write the known list");
    } else {
        let known = list(KNOWN_LIST);
        let known: Vec<&str> = (known.iter())
            .map(|l| l.split_once(": ").map_or(l.as_str(), |(f, _)| f))
            .collect();
        no_drift(
            "round-trip otherwise than selfhost/roundtrip.known says",
            files.len(),
            &drift(&differ, &known),
        );
    }
    grammar_edges(&exe, &dir);
    let bad = interpreted_disagreements(&exe);
    assert!(
        bad.is_empty(),
        "{} files of {SAMPLE_LIST} differ between `weir run` and the native build:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

/// Every `.weir` file under `dirs`, sorted, relative to the repository root.
fn weir_files(dirs: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    let mut left: Vec<PathBuf> = dirs.iter().map(|d| root().join(d)).collect();
    while let Some(dir) = left.pop() {
        for e in std::fs::read_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
            let p = e.expect("entry").path();
            if p.is_dir() {
                left.push(p);
            } else if p.extension().is_some_and(|x| x == "weir") {
                let p = p.strip_prefix(root()).expect("under root");
                out.push(p.display().to_string());
            }
        }
    }
    out.sort();
    out
}

/// Core W text is a program of its own (docs/architecture.md): the round trip built from its own
/// Core W (`weir elaborate selfhost/roundtrip.weir`, then `weir build -O` of that `.w`) prints
/// that Core W back as it is, and prints over every corpus file what the one built from its
/// `.weir` does. Every file of `examples/` and `wgrep/` and every program of `selfhost/`,
/// elaborated, is a fixed point of both front ends too.
#[test]
fn the_round_trip_is_a_fixed_point_of_its_own_core_w() {
    let dir = Scratch::new("selfhost-fix");
    let direct = build_native(&dir, "roundtrip");
    let core = weir(&["elaborate", "selfhost/roundtrip.weir"]);
    let own = dir.join("own.w");
    std::fs::write(&own, &core).expect("write the round trip's Core W");
    let rebuilt = build(&dir, own.to_str().expect("UTF-8 path"), "own");
    let once = Run {
        printed: core,
        code: Some(0),
    };
    assert!(
        native_roundtrip(&rebuilt, dir.path(), Path::new("own.w")) == once,
        "the round trip built from its own Core W does not print that Core W back"
    );
    let files = corpus_files();
    let bad: Vec<(String, String)> = par_map(&files, |f| {
        let a = native_roundtrip(&direct, root(), f);
        let b = native_roundtrip(&rebuilt, root(), f);
        let text = |r: &Run| String::from_utf8_lossy(&r.printed).into_owned();
        (a != b).then(|| (f.display().to_string(), first_diff(&text(&b), &text(&a))))
    })
    .into_iter()
    .flatten()
    .collect();
    no_drift("print otherwise once built from Core W", files.len(), &bad);

    let mut programs = weir_files(&["examples", "wgrep"]);
    // A module of selfhost/ is in the text of the programs that hold it, each hundreds of them.
    programs.extend((weir_files(&["selfhost"]).into_iter()).filter(|f| {
        let src = std::fs::read_to_string(root().join(f)).expect("read a program");
        src.contains("\nfn main(")
    }));
    assert!(programs.len() > 80, "only {} programs", programs.len());
    let bad: Vec<(String, String)> = par_map(&programs, |f| {
        let text = String::from_utf8(weir(&["elaborate", f])).expect("UTF-8 Core W");
        let name = format!("{}.w", f.replace('/', "_"));
        std::fs::write(dir.join(&name), &text).expect("write the elaboration");
        let run = native_roundtrip(&direct, dir.path(), Path::new(&name));
        let why = round_trip_diff(&run, &text).or_else(|| {
            let same = run.printed == text.as_bytes();
            (!same).then(|| {
                let again = String::from_utf8_lossy(&run.printed);
                format!("no fixed point: {}", first_diff(&again, &text))
            })
        });
        why.map(|why| (format!("{f} (elaborated)"), why))
    })
    .into_iter()
    .flatten()
    .collect();
    no_drift(
        "elaborate to text the two print apart",
        programs.len(),
        &bad,
    );
}

/// The module holding what the Weir front end must know of the prelude and std.
const STD_NAMES: &str = "selfhost/std_names.weir";

/// Effect `e` of `prog`, a trait's too, as a row of `selfhost/std_names.weir`.
fn effect_row(prog: &Program, e: &EffectDecl, served: bool) -> String {
    let mut row = e.ops.iter().flat_map(|o| o.row.iter().flatten());
    let stateless = !row.any(|(n, _)| prog.effects.iter().any(|x| x.name == *n));
    format!(
        "KnownEffect {{ name: \"{}\", generic: {}, stateless: {stateless}, served: {served} }},\n",
        e.name,
        !e.tparams.is_empty()
    )
}

/// `selfhost/std_names.weir`, from the prelude and std as the Rust front end loads them: it reads
/// each `pub` type and effect in a program that imports every one.
fn std_names(dir: &Scratch) -> String {
    let mut uses = String::new();
    let mut probes = String::new();
    let mut n = 0;
    for f in weir_files(&["std"]) {
        let module = f.trim_start_matches("std/").trim_end_matches(".weir");
        if module == "prelude" {
            continue;
        }
        let text = std::fs::read_to_string(root().join(&f)).expect("a std module");
        let mut items = Vec::new();
        for l in text.lines() {
            let item = |kw: &str| {
                let rest = l
                    .strip_prefix("pub ")?
                    .strip_prefix(kw)?
                    .strip_prefix(' ')?;
                rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .next()
            };
            if let Some(t) = item("struct").or_else(|| item("enum")) {
                _ = writeln!(probes, "fn t{n}(a: &Mutex[N{n}], b: &N{n}) -> Int {{ 0 }}");
                items.push(format!("{t} as N{n}"));
            } else if let Some(e) = item("effect").or_else(|| item("trait")) {
                _ = writeln!(probes, "fn e{n}(f: fn[c: N{n}](Int) -> Int) -> Int {{ 0 }}");
                items.push(format!("{e} as N{n}"));
            } else {
                continue;
            }
            n += 1;
        }
        if !items.is_empty() {
            let module = module.replace('/', "::");
            _ = writeln!(uses, "use std::{module}::{{{}}};", items.join(", "));
        }
    }
    let prelude: Vec<String> = {
        let an = Analysis::new("prelude.w", "fn main() -> Int { 0 }");
        let prog = an.program().expect("parses");
        (prog.effects.iter())
            .filter(|e| e.span.file == FileId::Prelude)
            .map(|e| e.name.clone())
            .collect()
    };
    for e in &prelude {
        _ = writeln!(probes, "fn p{e}(f: fn[c: {e}](Int) -> Int) -> Int {{ 0 }}");
    }
    let an = Analysis::new("std.w", &format!("{uses}{probes}"));
    let prog = match an.program() {
        Ok(p) => p,
        Err(e) => panic!("the probe of std does not parse: {e:?}"),
    };
    let core = |n: &str| -> &str {
        let i = prog
            .uses
            .iter()
            .flat_map(|u| &u.items)
            .find(|i| i.name == n);
        &i.expect("imported").core
    };
    let effect = |n: &str| (prog.effects.iter().find(|e| e.name == n)).expect("an effect");
    let served = |f: &weir::syntax::FnDecl| match &f.params[0].ty {
        Ty::Fn(t) => t.caps[0].region.is_some(),
        t => panic!("`{t}` is no `fn` type"),
    };
    let home = |t: &Ty| match t {
        Ty::Borrow(_, t, _) => match &**t {
            Ty::Named(_, h, _) => h.as_ref().map(|h| h.to_string()),
            Ty::Mutex(t) => match &**t {
                Ty::Named(_, h, _) => h.as_ref().map(|h| h.to_string()),
                t => panic!("`{t}` names no type"),
            },
            t => panic!("`{t}` names no type"),
        },
        t => panic!("`{t}` is no borrow"),
    };
    let (mut known, mut effects, mut homed) = (Vec::new(), Vec::new(), Vec::new());
    for f in prog.fns.iter().filter(|f| f.span.file == FileId::USER) {
        let (kind, n) = f.name.split_at(1);
        match kind {
            "p" => known.push(effect_row(prog, effect(n), served(f))),
            "e" => effects.push(effect_row(prog, effect(core(&format!("N{n}"))), served(f))),
            _ => {
                let name = core(&format!("N{n}"));
                // `Homes::owned`: a field holds its home's owner (R-Home clause 15).
                assert!(
                    home(&f.params[0].ty).is_none_or(|h| h == "_"),
                    "`{name}` is owned, which selfhost/fill.weir takes no std type to be: \
                     list it and push it onto `Homes::owned`"
                );
                if home(&f.params[1].ty).is_some() {
                    homed.push(format!("\"{name}\",\n"));
                }
            }
        }
    }
    let table = |doc: &str, name: &str, ty: &str, rows: &[String]| {
        let n = rows.len();
        format!(
            "\n// {doc}\npub const {name}: [{ty}; {n}] = [\n{}];\n",
            rows.concat()
        )
    };
    let text = "\
// What this front end must know of the prelude and std, neither of which it loads. Generated from
// them: `WEIR_BLESS=1 cargo test --profile gate --test selfhost std_names`.

// An effect, or a trait, by its Core W name: whether it has type parameters, whether no op of it
// declares a row that names an effect, and whether its capability serves a region (R-Home
// clause 5).
pub struct KnownEffect: copy {
    pub name: Str,
    pub generic: Bool,
    pub stateless: Bool,
    pub served: Bool,
}
"
    .to_string()
        + &table("The prelude's effects.", "PRELUDE", "KnownEffect", &known)
        + &table(
            "std's `pub` effects.",
            "STD_EFFECTS",
            "KnownEffect",
            &effects,
        )
        + &table(
            "std's `pub` homed structs and enums, none of them owned.",
            "STD_HOMED",
            "Str",
            &homed,
        );
    let file = dir.join("std_names.weir");
    std::fs::write(&file, text).expect("write the generated module");
    weir(&["fmt", "--write", file.to_str().expect("UTF-8 path")]);
    std::fs::read_to_string(&file).expect("read the generated module")
}

/// `selfhost/std_names.weir` is what std and the prelude make it.
#[test]
fn std_names_are_current() {
    let want = std_names(&Scratch::new("selfhost-std"));
    let path = root().join(STD_NAMES);
    if std::env::var_os("WEIR_BLESS").is_some() {
        std::fs::write(path, want).expect("write selfhost/std_names.weir");
        return;
    }
    let got = std::fs::read_to_string(path).unwrap_or_default();
    let stale = (got != want).then(|| {
        let why = format!(
            "{}; WEIR_BLESS=1 rewrites it, then `weir interface --bless {STD_NAMES}`",
            first_diff(&got, &want)
        );
        (STD_NAMES.to_string(), why)
    });
    no_drift("are not what std makes them", 1, stale.as_slice());
}

/// The files of `selfhost/roundtrip.sample` on which `weir run selfhost/roundtrip.weir` prints
/// something other than the native build `exe` does, exit code included, each with the first
/// difference: the interpreter's agreement with the native backend on an eight-thousand-line
/// program. A listed path that is no file is skipped with a message.
fn interpreted_disagreements(exe: &Path) -> Vec<String> {
    let (files, gone): (Vec<String>, Vec<String>) = (list(SAMPLE_LIST).into_iter())
        .filter(|l| !l.is_empty())
        .partition(|f| root().join(f).is_file());
    for f in &gone {
        eprintln!("{SAMPLE_LIST}: `{f}` is no file; skipped (remove its line)");
    }
    assert!(!files.is_empty(), "{SAMPLE_LIST} names no file");
    par_map(&files, |f| {
        let native = native_roundtrip(exe, root(), Path::new(f));
        let out = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(root())
            .args([
                "run",
                "--max-fuel",
                "1000000000",
                "selfhost/roundtrip.weir",
                "--",
            ])
            .arg(f)
            .output()
            .expect("run the round trip");
        let text = String::from_utf8_lossy(&out.stdout);
        // `weir run` follows the program's output with its outcome and trace lines.
        let Some(at) = text.rfind("outcome: ") else {
            return Some(format!("{f}: no outcome line in {text:?}"));
        };
        let code = match text[at..].lines().next() {
            Some("outcome: exit 0") => Some(0),
            Some("outcome: exit 1") => Some(1),
            other => return Some(format!("{f}: interpreted {other:?}")),
        };
        let interp = Run {
            printed: text[..at].as_bytes().to_vec(),
            code,
        };
        (interp != native).then(|| {
            format!(
                "{f}: interpreted exit {:?}, native exit {:?}; {}",
                interp.code,
                native.code,
                first_diff(
                    &String::from_utf8_lossy(&interp.printed),
                    &String::from_utf8_lossy(&native.printed)
                )
            )
        })
    })
    .into_iter()
    .flatten()
    .collect()
}
