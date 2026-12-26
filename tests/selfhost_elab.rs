//! The self-hosted elaborator (`selfhost/elab/`, docs/research/selfhost-elab.md) against `weir
//! elaborate`: `selfhost/weirc.weir --core` prints the same text for every self-hosted program,
//! example and accept case that `weir elaborate` elaborates.
//!
//! No landing runs it, as none runs tests/selfhost.rs.

mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use common::{Scratch, par_map};
use weir::stdlib::{PRELUDE, builtin_home};
use weir::syntax::{Builtin, TYPE_KEYWORDS};

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn run(cmd: &mut Command) -> Output {
    cmd.current_dir(root()).output().expect("run")
}

fn weir() -> Command {
    Command::new(env!("CARGO_BIN_EXE_weir"))
}

/// How `exe` elaborates `file` otherwise than `weir elaborate`, which refuses some of the files:
/// `None` for those.
fn differs(exe: &Path, file: &Path) -> Option<Result<(), String>> {
    let want = run(weir().arg("elaborate").arg(file));
    if !want.status.success() {
        return None;
    }
    let got = run(Command::new(exe).arg("--core").arg(file));
    if !got.status.success() {
        let said = String::from_utf8_lossy(&got.stderr);
        return Some(Err(format!("{}: {said}", got.status)));
    }
    if got.stdout == want.stdout {
        return Some(Ok(()));
    }
    let (got, want) = (
        String::from_utf8_lossy(&got.stdout),
        String::from_utf8_lossy(&want.stdout),
    );
    let mut lines = got.lines().zip(want.lines()).enumerate();
    Some(Err(match lines.find(|(_, (g, w))| g != w) {
        Some((i, (g, w))) => format!("line {}:\n  got:  {g}\n  want: {w}", i + 1),
        None => "one text ends before the other".into(),
    }))
}

/// What names no program, and code nested deeper than the stack holds, are refused by name.
#[test]
fn refuses_what_it_cannot_load_or_hold() {
    let dir = Scratch::new("selfhost-refusals");
    let exe = selfhost::ASM.program("weirc");
    let (open, end) = ("match x { 1 => ".repeat(900), ", _ => 0 }".repeat(900));
    let guards: String = (0..1000)
        .map(|i| format!("y if y == {i} => {i}, "))
        .collect();
    let cases: [(&str, Vec<u8>, &str); 6] = [
        (
            "missing.weir",
            b"use nosuch::{f};\nfn main() -> Int { f() }\n".to_vec(),
            "missing.weir:1:1: error[S-Module]: cannot load module `nosuch` (nosuch.weir)\n",
        ),
        (
            "std_missing.weir",
            b"use std::nosuch;\nfn main() -> Int { 0 }\n".to_vec(),
            "std_missing.weir:1:1: error[S-Module]: cannot load module `std`",
        ),
        (
            "bytes.weir",
            b"fn main() -> Int { 0 } // \xff\n".to_vec(),
            "weirc: outside the slice: bytes that are no UTF-8 in module `bytes`\n",
        ),
        (
            "matches.weir",
            format!("fn main() -> Int {{ let x = 1; {open}x{end} }}\n").into(),
            "weirc: outside the slice: code nested this deep at matches.weir:1:",
        ),
        (
            "guards.weir",
            format!("fn main() -> Int {{ let x = 1; match x {{ {guards}_ => 0 }} }}\n").into(),
            "weirc: outside the slice: code nested this deep at guards.weir:1:31 in `main`\n",
        ),
        (
            "text.txt",
            Vec::new(),
            "weirc: outside the slice: a program that is no `.weir` file, `text.txt`\n",
        ),
    ];
    for (name, text, _) in &cases {
        std::fs::write(dir.join(name), text).expect("write a program");
    }
    let mut wanted: Vec<(&str, String)> = (cases.iter())
        .map(|(n, _, w)| (*n, w.to_string()))
        .collect();
    for (name, want) in [
        ("gone.weir", "a program with no file, `gone.weir`\n"),
        (".", "a program that is no `.weir` file, `.`\n"),
        ("", "a program that is no `.weir` file, ``\n"),
        (
            "../up.weir",
            "a program outside the directory this runs in, `../up.weir`\n",
        ),
    ] {
        wanted.push((name, format!("weirc: outside the slice: {want}")));
    }
    for (name, want) in wanted {
        for mode in ["--core", "--check"] {
            let out = Command::new(&exe)
                .args([mode, name])
                .current_dir(dir.path())
                .output()
                .expect("run weirc");
            let said = String::from_utf8_lossy(&out.stderr);
            // A fault of the program is told as `weir check` tells it; the rest is refused.
            let code = if want.contains("error[") { 1 } else { 2 };
            assert_eq!(out.status.code(), Some(code), "{mode} {name}: {said}");
            assert!(said.starts_with(&want), "{mode} {name}: {said}");
            assert!(out.stdout.is_empty(), "{mode} {name} printed");
        }
    }
}

#[test]
fn elaborates_every_program_as_weir_does() {
    let exe = selfhost::ASM.program("weirc");
    let mut files = common::case_files_ext(root(), "selfhost", "weir");
    files.push(root().join("selfhost/surface/dump.weir"));
    files.extend(common::case_files_ext(
        root(),
        "tests/selfhost_elab",
        "weir",
    ));
    files.extend(common::surface_example_files());
    files.extend(common::case_files_ext(
        root(),
        "tests/surface/accept",
        "weir",
    ));
    // Each is named as `weir elaborate` names it from the root: a path beneath it.
    let files: Vec<&Path> = (files.iter())
        .map(|f| f.strip_prefix(root()).expect("a file of the repository"))
        .collect();
    // `stdlib::FILES` has `clone` before `cli`, so the two print std::clone at another place.
    let files: Vec<&Path> = (files.into_iter())
        .filter(|f| *f != Path::new("examples/words.weir"))
        .collect();
    let results = par_map(&files, |f| differs(&exe, f));
    let compared = results.iter().flatten().count();
    assert!(compared > 1000, "only {compared} programs");
    let mut bad = String::new();
    for (f, r) in files.iter().zip(&results) {
        if let Some(Err(e)) = r {
            writeln!(bad, "{}: {e}", f.display()).expect("write to a String");
        }
    }
    assert!(bad.is_empty(), "{bad}");
}

/// `selfhost/builtin.weir` has every built-in function of the compiler's by its name, those of
/// `std::prelude` marked, and no other.
#[test]
fn the_built_ins_are_the_compilers() {
    let dir = Scratch::new("selfhost-builtins");
    let exe: PathBuf = dir.join("builtins");
    let built = run((weir().args(["build", "selfhost/builtins.weir", "-o"])).arg(&exe));
    assert!(built.status.success(), "builtins: {built:?}");
    let out = run(&mut Command::new(&exe));
    assert!(out.status.success(), "{out:?}");
    let got = String::from_utf8(out.stdout).expect("the names are text");
    let mut got: Vec<&str> = got.lines().collect();
    let want: Vec<String> = Builtin::all()
        .map(Builtin::name)
        .map(|n| match builtin_home(n) {
            Some(PRELUDE) => format!("* {n}"),
            _ => n.to_string(),
        })
        .collect();
    let mut want: Vec<&str> = want.iter().map(String::as_str).collect();
    got.sort_unstable();
    want.sort_unstable();
    assert_eq!(got, want);
}

/// `selfhost/elab/builtin.weir`'s type names are the compiler's (`WEIR_BLESS=1` writes them).
#[test]
fn the_type_names_are_the_compilers() {
    let path = root().join("selfhost/elab/builtin.weir");
    let mut types = TYPE_KEYWORDS.to_vec();
    types.push("Atomic");
    types.sort_unstable();
    types.dedup();
    let mut want = format!("const TYPES: [Str; {}] = [\n", types.len());
    for t in types {
        writeln!(want, "    \"{t}\",").expect("write");
    }
    want.push_str("];\n");
    let text = std::fs::read_to_string(&path).expect("read builtin.weir");
    let at = text.find("const TYPES").expect("the table");
    let end = text.rfind("];\n").expect("the table's end") + 3;
    if std::env::var("WEIR_BLESS").is_ok() {
        std::fs::write(&path, format!("{}{want}{}", &text[..at], &text[end..])).expect("write");
        return;
    }
    assert!(
        text[at..end] == want,
        "selfhost/elab/builtin.weir is stale: run this test with WEIR_BLESS=1"
    );
}
