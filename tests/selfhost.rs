//! The self-hosted Core W front end (`selfhost/`, docs/research/selfhost.md) against the Rust one,
//! over every `.w` file of `tests/corpus`, case-parallel (`common::par_map`). Tier `check`
//! (docs/process.md §8.3): it builds the Weir lexer and the round trip natively, and runs a
//! sample of each interpreted.
//!
//! The lexer's oracle is src/syntax/lex.rs itself. Its `lex` and `Tok` are private to
//! `weir::syntax`, so this suite compiles that file into a module of its own (`corew::lex`), with
//! the library's public syntax types for its `super::*`: the same code, no change to src/.
//! Both sides print a token per line, `<kind> <lo> <hi> <value>`, or one `error <lo> <hi> <message>`
//! line for a source that does not lex.

mod common;

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use common::{Scratch, par_map};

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

/// Compares `run(file)` with the Rust lexer's tokens over `files`; panics naming each mismatch.
fn compare(files: &[PathBuf], run: impl Fn(&Path) -> String + Sync) {
    let bad: Vec<String> = par_map(files, |f| {
        let src = std::fs::read_to_string(root().join(f)).expect("corpus file is UTF-8");
        let got = run(f);
        let want = rust_tokens(&src);
        (got != want).then(|| format!("{}: {}", f.display(), first_diff(&got, &want)))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(
        bad.is_empty(),
        "{} of {} files lex differently:\n{}",
        bad.len(),
        files.len(),
        bad.join("\n")
    );
}

/// `weir build -O selfhost/<main>.weir` into `dir`, the executable's path.
fn build_native(dir: &Scratch, main: &str) -> PathBuf {
    let exe = dir.join(main);
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .args(["build", "-O", &format!("selfhost/{main}.weir"), "-o"])
        .arg(&exe)
        .output()
        .expect("run weir build");
    assert!(
        out.status.success(),
        "weir build -O selfhost/{main}.weir failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    exe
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
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .args(["test", "selfhost/keep.weir"])
        .output()
        .expect("run the diagnostic consumer");
    assert!(out.status.success(), "{out:?}");
}

/// The corpus files the self-hosted front end round-trips, one path per line, sorted:
/// `selfhost/roundtrip.pass`.
const PASS_LIST: &str = "selfhost/roundtrip.pass";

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
        let (ok, want) = elaborate(&input);
        assert!(ok, "Rust parser rejected {src}");
        assert_eq!(first.printed, want, "{src}");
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

/// `weir elaborate <f>`: its output and whether it succeeded.
fn elaborate(f: &Path) -> (bool, Vec<u8>) {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .arg("elaborate")
        .arg(f)
        .output()
        .expect("run weir elaborate");
    (out.status.success(), out.stdout)
}

/// Whether `got` is the round trip of a file `weir elaborate` printed `want` for: byte for byte
/// the same with exit 0, or, for a file `weir elaborate` refuses, an `error` line with exit 1.
fn round_trips(got: &Run, (ok, want): &(bool, Vec<u8>)) -> bool {
    if *ok {
        got.code == Some(0) && got.printed == *want
    } else {
        got.code == Some(1) && got.printed.starts_with(b"error ")
    }
}

/// The lines of a list file under the repository root, or none when it does not exist.
fn list(path: &str) -> Vec<String> {
    match std::fs::read_to_string(root().join(path)) {
        Ok(text) => text.lines().map(str::to_string).collect(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Vec::new(),
        Err(e) => panic!("read {path}: {e}"),
    }
}

/// The pinned list's verdict: the pinned paths that are no corpus file (renamed or removed
/// cases), the pinned files that no longer round-trip, and how many corpus files round-trip
/// that the list does not pin. Only the first two fail the test: the share may only grow.
#[derive(PartialEq, Debug)]
struct Verdict<'a> {
    gone: Vec<&'a str>,
    lost: Vec<&'a str>,
    unlisted: usize,
}

fn verdict<'a>(pinned: &'a [String], files: &[String], passing: &[String]) -> Verdict<'a> {
    let files: HashSet<&str> = files.iter().map(String::as_str).collect();
    let pins: HashSet<&str> = pinned.iter().map(String::as_str).collect();
    let passing_set: HashSet<&str> = passing.iter().map(String::as_str).collect();
    Verdict {
        gone: (pinned.iter().map(String::as_str))
            .filter(|p| !files.contains(p))
            .collect(),
        lost: (pinned.iter().map(String::as_str))
            .filter(|p| files.contains(p) && !passing_set.contains(p))
            .collect(),
        unlisted: passing
            .iter()
            .filter(|p| !pins.contains(p.as_str()))
            .count(),
    }
}

/// `verdict` on a small list: a file the list does not pin never fails, a pinned file that is no
/// corpus file is reported as gone, and a pinned file that does not round-trip as lost.
#[test]
fn pin_verdict_only_fails_on_pinned_files() {
    let s = |xs: &[&str]| -> Vec<String> { xs.iter().map(|x| x.to_string()).collect() };
    let files = s(&["a.w", "b.w", "c.w", "d.w"]);
    let passing = s(&["a.w", "c.w", "d.w"]);
    let pinned = s(&["a.w", "b.w", "gone.w"]);
    assert_eq!(
        verdict(&pinned, &files, &passing),
        Verdict {
            gone: vec!["gone.w"],
            lost: vec!["b.w"],
            unlisted: 2,
        }
    );
    let pinned = s(&["a.w"]);
    assert_eq!(
        verdict(&pinned, &files, &passing),
        Verdict {
            gone: vec![],
            lost: vec![],
            unlisted: 2,
        }
    );
}

/// The native round trip (`weir build -O selfhost/roundtrip.weir`) prints byte for byte what
/// `weir elaborate` prints for every file of `selfhost/roundtrip.pass` (a file `weir elaborate`
/// refuses counts when the self-hosted parser refuses it too), so the share of the corpus it
/// round-trips never falls. Every corpus `.w` file is run, and a file the list does not pin is
/// never a failure: the test reports how many such files round-trip, and `WEIR_BLESS=1`
/// rewrites the list with every file that round-trips now. A pinned path that is no longer a
/// corpus file (a renamed case) fails until its line is removed or the list re-blessed. The same
/// build then checks `weir run` against itself on `selfhost/roundtrip.sample`
/// (`interpreted_disagreements`).
#[test]
fn roundtrip_share_never_falls() {
    let dir = Scratch::new("selfhost-rt");
    let exe = build_native(&dir, "roundtrip");
    grammar_edges(&exe, &dir);
    let files: Vec<String> = (corpus_files().iter())
        .map(|f| f.display().to_string())
        .collect();
    assert!(files.len() > 6000, "only {} corpus files", files.len());
    let passed: Vec<bool> = par_map(&files, |f| {
        let run = native_roundtrip(&exe, root(), Path::new(f));
        round_trips(&run, &elaborate(Path::new(f)))
    });
    let mut passing: Vec<String> = (files.iter().zip(&passed))
        .filter(|(_, ok)| **ok)
        .map(|(f, _)| f.clone())
        .collect();
    passing.sort();
    eprintln!(
        "selfhost round trip: {} of {} corpus files",
        passing.len(),
        files.len()
    );
    let bad = interpreted_disagreements(&exe);
    assert!(
        bad.is_empty(),
        "{} files of {SAMPLE_LIST} differ between `weir run` and the native build:\n{}",
        bad.len(),
        bad.join("\n")
    );
    if std::env::var_os("WEIR_BLESS").is_some() {
        let mut text = passing.join("\n");
        text.push('\n');
        std::fs::write(root().join(PASS_LIST), text).expect("write the pass list");
        return;
    }
    let pinned = list(PASS_LIST);
    let v = verdict(&pinned, &files, &passing);
    if v.unlisted > 0 {
        eprintln!(
            "selfhost round trip: {} files round-trip that {PASS_LIST} does not list \
             (WEIR_BLESS=1 adds them)",
            v.unlisted
        );
    }
    assert!(
        v.gone.is_empty(),
        "{} files of {PASS_LIST} are no corpus file: remove their lines, or re-bless with \
         WEIR_BLESS=1:\n{}",
        v.gone.len(),
        v.gone.join("\n")
    );
    assert!(
        v.lost.is_empty(),
        "{} files of {PASS_LIST} no longer round-trip:\n{}",
        v.lost.len(),
        v.lost.join("\n")
    );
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
