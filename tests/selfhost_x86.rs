//! The backend that needs no LLVM (`selfhost/asm.weir`, docs/research/selfhost-x86.md): it compiles a
//! program to x86-64 code and links it itself, and the program ends and traces as `weir run` says.
//!
//! A program outside the slice of lowering is refused, which tests/selfhost_native.rs counts. As
//! that suite, in no landing that leaves selfhost/ as it is.

mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::path::Path;
use std::process::{Command, Output};
use std::time::Duration;

use common::{OutputWithin, Scratch, par_map};
use selfhost::ASM;

/// How many of `programs` it compiles.
const COMPILED: usize = 53;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn weir(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .env("WEIR_DEVICE", "sim")
        .args(args)
        .output()
        .expect("run weir")
}

fn utf8(p: &Path) -> &str {
    p.to_str().expect("a UTF-8 path")
}

/// What a run printed, the site of a halt cut: the backend writes none yet.
fn without_sites(out: &[u8]) -> String {
    let text = String::from_utf8_lossy(out);
    let lines = text.lines().map(|l| match l.rsplit_once("\" at ") {
        Some((said, _)) if l.starts_with("outcome: halt ") => format!("{said}\""),
        _ => l.to_string(),
    });
    lines.collect::<Vec<_>>().join("\n")
}

#[test]
fn programs_run_as_weir_run_says() {
    let files = common::case_files(root(), "tests/selfhost_native");
    let bad = par_map(&files, |f| {
        let dir = Scratch::new("selfhost-x86-run");
        let (exe, name) = (dir.join("p"), utf8(f).to_string());
        let built = ASM.build(&ASM.exe(), &["--check"], f, &exe);
        if !built.status.success() {
            let why = String::from_utf8_lossy(&built.stderr).into_owned();
            return Some(format!("{name}: {:?}: {why}", built.status.code()));
        }
        let ran = Command::new(&exe)
            .current_dir(dir.path())
            .env("WEIR_RT", "--sequential-par --report")
            .env("WEIR_DEVICE", "sim")
            .output_within(Duration::from_secs(10));
        let Ok(ran) = ran else {
            return Some(format!("{name}: it never ends"));
        };
        let (got, want) = (
            without_sites(&ran.stdout),
            without_sites(&weir(&["run", &name]).stdout),
        );
        (got != want).then(|| format!("{name}: got {got:?}, `weir run` {want:?}"))
    });
    let bad: Vec<String> = bad.into_iter().flatten().collect();
    for b in &bad {
        eprintln!("DRIFT {}", b.replace('\n', " / "));
    }
    assert!(bad.is_empty(), "{} programs differ", bad.len());
    assert_eq!(files.len(), COMPILED, "programs");
}

/// It compiles itself, and what it makes of itself is what that makes of it.
#[test]
fn stage_asm_compiles_itself() {
    let dir = Scratch::new("selfhost-x86");
    let main = Path::new("selfhost/asm.weir");
    let (second, third) = (dir.join("second"), dir.join("third"));
    let built = ASM.build(&ASM.exe(), &["--check"], main, &second);
    assert!(built.status.success(), "{built:?}");
    let built = ASM.build(&second, &["--check"], main, &third);
    assert!(built.status.success(), "the second stage: {built:?}");
    let read = |p: &Path| std::fs::read(p).expect("a stage");
    assert!(
        read(&second) == read(&third),
        "the third stage's program differs from the second's"
    );
}

/// The encoder's bytes are those scripts/encodings.py held to `llvm-mc`'s.
#[test]
fn the_encoder_writes_what_llvm_mc_does() {
    for of in ["selfhost/encodings.weir", "selfhost/encodings_arm64.weir"] {
        let out = weir(&["test", "--native", of]);
        assert!(
            out.status.success(),
            "{of}: {}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
}
