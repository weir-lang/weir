//! The kept check (docs/state-machines.md F-Checks): a checked run keeps its program's accepted
//! check in the per-user cache, under a key of the binary and every input its load read, and a
//! later run by the same binary reads it back; any change of those inputs is a miss.

use std::path::{Path, PathBuf};
use std::process::Command;

use super::common::{self, OutputWithin, Scratch};
use weir::Analysis;
use weir::cli::{self, Gate, TestRunner};
use weir::diagnostics::Layout;
use weir::interp::{ExploreBudget, Limits};
use weir::package::{FsLoader, Packages};

/// `bin <args>` in `cwd` with the per-user cache in `cache` and the kept check on (no
/// `WEIR_CHECK_CACHE`, no schema reach recording; a mutation pass's `WEIR_SCHEMA_MUTANT` is
/// kept, so the run is the mutant's): (exit code, stdout, stderr).
fn kept_run(bin: &Path, cwd: &Path, cache: &Path, args: &[&str]) -> (i32, String, String) {
    // A binary just copied can be busy for a moment: a child another test thread forked holds
    // the copy's write descriptor until its own exec.
    const ETXTBSY: i32 = 26;
    let run = || {
        Command::new(bin)
            .current_dir(cwd)
            .env("XDG_CACHE_HOME", cache)
            .env_remove("WEIR_CHECK_CACHE")
            .env_remove("WEIR_SCHEMA_REACH")
            .args(args)
            .output_within(common::RUN_LIMIT)
    };
    let mut out = run();
    for _ in 0..200 {
        if !matches!(&out, Err(e) if e.raw_os_error() == Some(ETXTBSY)) {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
        out = run();
    }
    let out = out.expect("run weir");
    (
        out.status.code().expect("exit code"),
        String::from_utf8(out.stdout).expect("utf-8 stdout"),
        String::from_utf8(out.stderr).expect("utf-8 stderr"),
    )
}

/// The kept checks in `cache` (an `XDG_CACHE_HOME`), by path.
fn entries(cache: &Path) -> Vec<PathBuf> {
    let Ok(rd) = std::fs::read_dir(cache.join("weir")) else {
        return Vec::new();
    };
    let mut out: Vec<PathBuf> = (rd.flatten())
        .map(|e| e.path())
        .filter(|p| {
            p.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with("check-"))
        })
        .collect();
    out.sort();
    out
}

/// An app whose `main` calls a function of the package `geo` it depends on, `geo` blessed.
fn app(dir: &Scratch) -> PathBuf {
    let files: [(&str, &[(&str, &str)]); 2] = [
        (
            "geo",
            &[
                ("weir.pkg", "package geo\n"),
                (
                    "shapes.weir",
                    "pub fn area(w: Int, h: Int) -> Int {\n    w *% h\n}\n",
                ),
            ],
        ),
        (
            "app",
            &[
                ("weir.pkg", "package app\ndep geo path ../geo\n"),
                (
                    "main.weir",
                    "use geo::shapes::{area};\n\nfn main() -> Int {\n    area(2, 3)\n}\n",
                ),
            ],
        ),
    ];
    for (pkg, written) in files {
        std::fs::create_dir_all(dir.join(pkg)).expect("mkdir");
        for (file, text) in written {
            std::fs::write(dir.join(pkg).join(file), text).expect("write");
        }
    }
    let (code, _, err) = super::weir_in(&dir.join("geo"), &["interface", "--bless", "shapes.weir"]);
    assert_eq!(code, 0, "{err}");
    dir.join("app")
}

/// A run keeps one entry, read back by the same run again; a byte of the entry file or of the
/// dependency's module changed is a miss, which keeps an entry of its own, and a torn entry is
/// rewritten, never an error. A copy of the binary has its build id, so its key.
#[test]
fn a_kept_check_is_keyed_by_every_input_and_the_binary() {
    let dir = Scratch::new("cli-kept");
    let app = app(&dir);
    let cache = dir.join("cache");
    let bin = Path::new(env!("CARGO_BIN_EXE_weir"));
    let run = |bin: &Path| kept_run(bin, &app, &cache, &["run", "main.weir"]);
    let first = run(bin);
    assert_eq!(
        first,
        (0, "outcome: value 6\ntrace: \n".into(), String::new())
    );
    let kept = entries(&cache);
    assert_eq!(kept.len(), 1, "{kept:?}");
    let entry = std::fs::read(&kept[0]).expect("read entry");
    assert_eq!(run(bin), first);
    assert_eq!(
        entries(&cache),
        kept,
        "the same program and binary share one key"
    );
    std::fs::write(&kept[0], &entry[..entry.len() - 1]).expect("tear the entry");
    assert_eq!(run(bin), first);
    assert_eq!(
        std::fs::read(&kept[0]).expect("read entry"),
        entry,
        "rewritten whole"
    );
    let shapes = dir.join("geo").join("shapes.weir");
    let text = std::fs::read_to_string(&shapes).expect("read module");
    std::fs::write(&shapes, text.replace("w *% h", "h *% w")).expect("edit module");
    assert_eq!(run(bin), first);
    assert_eq!(
        entries(&cache).len(),
        2,
        "a dependency's module is in the key"
    );
    let main = app.join("main.weir");
    let text = std::fs::read_to_string(&main).expect("read main");
    std::fs::write(&main, text.replace("area(2, 3)", "area(3, 2)")).expect("edit main");
    assert_eq!(run(bin), first);
    assert_eq!(entries(&cache).len(), 3, "the entry file is in the key");
    let copy = dir.join("weir-copy");
    std::fs::copy(bin, &copy).expect("copy the binary");
    assert_eq!(run(&copy), first);
    assert_eq!(entries(&cache).len(), 3, "a copy is the same binary");
}

/// An unchecked run, a run with the cache switched off and a run recording a schema build's
/// reach neither read nor keep a check.
#[test]
fn unchecked_switched_off_and_recording_runs_keep_nothing() {
    let dir = Scratch::new("cli-kept-off");
    let app = app(&dir);
    let cache = dir.join("cache");
    let bin = Path::new(env!("CARGO_BIN_EXE_weir"));
    let (code, _, err) = kept_run(bin, &app, &cache, &["run", "--unchecked", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    for (var, value) in [
        ("WEIR_CHECK_CACHE", "0".into()),
        ("WEIR_SCHEMA_REACH", dir.join("reach").into_os_string()),
    ] {
        let off = Command::new(bin)
            .current_dir(&app)
            .env("XDG_CACHE_HOME", &cache)
            .env(var, value)
            .args(["run", "main.weir"])
            .output_within(common::RUN_LIMIT)
            .expect("run weir");
        assert!(off.status.success(), "{off:?}");
        assert_eq!(entries(&cache), Vec::<PathBuf>::new(), "{var}");
    }
}

/// Started through the dynamic loader, `/proc/self/exe` names the loader, whose build id every
/// weir would share: such a run keeps nothing and reads nothing, the same binary run directly
/// keeps its own entry, which the loader's run then leaves alone.
#[test]
fn a_run_through_the_loader_keeps_nothing() {
    let loader = Path::new("/lib64/ld-linux-x86-64.so.2");
    if !loader.exists() {
        return;
    }
    let dir = Scratch::new("cli-kept-ldso");
    let app = app(&dir);
    let cache = dir.join("cache");
    let bin = env!("CARGO_BIN_EXE_weir");
    let through = || kept_run(loader, &app, &cache, &[bin, "run", "main.weir"]);
    let first = through();
    assert_eq!(first.0, 0, "{first:?}");
    assert_eq!(entries(&cache), Vec::<PathBuf>::new());
    assert_eq!(
        kept_run(Path::new(bin), &app, &cache, &["run", "main.weir"]),
        first
    );
    let kept = entries(&cache);
    assert_eq!(kept.len(), 1, "{kept:?}");
    let entry = std::fs::read(&kept[0]).expect("read entry");
    assert_eq!(through(), first);
    assert_eq!(entries(&cache), kept);
    assert_eq!(std::fs::read(&kept[0]).expect("read entry"), entry);
}

/// `weir run` (or `weir test` when `test`) of `path`, loaded to keep its check in `cache`, in
/// process: what it prints and its exit, and whether it ran the program's check.
fn kept_in_process(path: &Path, cache: &Path, test: bool) -> ((String, String), bool) {
    let cmd = match test {
        true => cli::Command::Test {
            runner: TestRunner::Run,
            budget: ExploreBudget::default(),
            limits: Limits::default(),
            coins: Vec::new(),
            filter: Vec::new(),
        },
        false => cli::Command::Run {
            gate: Gate::Checked,
            coins: Default::default(),
            explain: false,
            trace: None,
            limits: Limits {
                fuel: Limits::RUN_FUEL,
                ..Limits::default()
            },
        },
    };
    let src = std::fs::read_to_string(path).expect("read program");
    let shown = path.to_str().expect("utf-8 path");
    let opts = cmd.load_options(false);
    let an = Analysis::load_kept_in(shown, &src, &FsLoader, opts, cache.to_path_buf());
    let packages = Packages::of(&an).expect("packages");
    let printed = cli::printed(&an, &packages, &cmd, Layout::Human);
    ((format!("{:?}", printed.exit), printed.text), an.checked())
}

/// A program run twice in process: the first checks and keeps, the second runs from the kept
/// check without checking, printing the same.
fn runs_from_its_kept_check(path: &Path, cache: &Path) {
    std::fs::create_dir_all(cache).expect("mkdir cache");
    let (first, checked) = kept_in_process(path, cache, false);
    assert!(checked, "a first run checks: {first:?}");
    assert_eq!(kept_in_process(path, cache, false), (first, false));
}

#[test]
fn a_loose_program_runs_from_its_kept_check() {
    let dir = Scratch::new("cli-kept-loose");
    let main = dir.join("main.weir");
    let src = "use std::buf::{Buf};\n\nfn main() -> Int with Alloc {\n    let b: Buf<u8> = Buf::new();\n    b.len().wrap::<Int>() +% 3\n}\n";
    std::fs::write(&main, src).expect("write");
    runs_from_its_kept_check(&main, &dir.join("cache"));
}

/// A package's interface diagnostics need the check; a kept one implies they are empty.
#[test]
fn a_package_program_runs_from_its_kept_check() {
    let dir = Scratch::new("cli-kept-pkg");
    let app = app(&dir);
    runs_from_its_kept_check(&app.join("main.weir"), &dir.join("cache"));
}

#[test]
fn a_checked_edit_invalidates_its_callers_and_keeps_the_old_branch() {
    let dir = Scratch::new("cli-kept-edit");
    let cache = dir.join("cache");
    let bin = Path::new(env!("CARGO_BIN_EXE_weir"));
    let check = |body: &str| {
        let src = format!("fn value() -> Int {{ {body} }}\nfn main() -> Int {{ value() }}\n");
        std::fs::write(dir.join("main.weir"), src).unwrap();
        kept_run(bin, dir.path(), &cache, &["check", "main.weir"])
    };
    let first = check("1");
    assert_eq!(first, (0, "ok\n".to_owned(), String::new()));
    assert_eq!(entries(&cache).len(), 1);
    assert_eq!(check("false").0, 1);
    assert_eq!(check("2"), first);
    assert_eq!(check("1"), first);
    assert_eq!(entries(&cache).len(), 2);
    let (code, _, err) = kept_run(
        bin,
        dir.path(),
        &cache,
        &["check", "--explain", "2", "main.weir"],
    );
    assert_eq!(code, 0, "{err}");
}

/// An intact artifact for another invocation is a miss, not just a file with a good checksum.
#[test]
fn kept_llvm_separates_modes_and_replays_notes_to_a_new_destination() {
    let dir = Scratch::new("cli-kept-llvm");
    let cache = dir.join("cache");
    let bin = Path::new(env!("CARGO_BIN_EXE_weir"));
    let path = dir.join("main.w");
    let src = "fn main() -> Int {\n    let f = |x: Int| -> Int { x +% 1 };\n    f(1)\n}\n";
    std::fs::write(&path, src).unwrap();
    let run = |args: &[&str]| kept_run(bin, dir.path(), &cache, args);
    let artifacts = || {
        std::fs::read_dir(cache.join("weir"))
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| {
                p.file_name()
                    .unwrap()
                    .to_string_lossy()
                    .starts_with("llvm-")
            })
            .collect::<Vec<_>>()
    };
    let opts = ["build", "--emit-llvm", "-O", "--instances", "main.w"];
    let first = run(&opts);
    assert_eq!(first.0, 0, "{}", first.2);
    assert!(first.1.contains(" alwaysinline ") && first.2.contains("instances:"));
    let file = artifacts().pop().unwrap();
    let (code, stdout, stderr) = run(&[&opts[..], &["-o", "copy.ll"]].concat());
    assert_eq!((code, stdout, stderr), (0, String::new(), first.2.clone()));
    assert_eq!(
        std::fs::read_to_string(dir.join("copy.ll")).unwrap(),
        first.1
    );
    assert_eq!(run(&[&opts[..], &["-o", "."]].concat()).0, 7);
    let plain = run(&["build", "--emit-llvm", "main.w"]);
    assert_eq!(plain.0, 0, "{}", plain.2);
    assert!(!plain.1.contains(" alwaysinline ") && plain.2.is_empty());
    let other = artifacts().into_iter().find(|p| *p != file).unwrap();
    std::fs::copy(other, &file).unwrap();
    assert_eq!(run(&opts), first);
    std::fs::write(file, b"torn").unwrap();
    assert_eq!(run(&opts), first);
    std::fs::write(path, src.replace("f(1)", "f(2)")).unwrap();
    let edited = run(&opts);
    assert_eq!(edited.0, 0, "{}", edited.2);
    assert_ne!(edited.1, first.1);
}

/// A kept interpreter check must carry the owner brand that only native lowering reads.
#[test]
fn build_after_run_preserves_a_borrowed_owners_brand() {
    let dir = Scratch::new("cli-kept-owner");
    let cache = dir.join("cache");
    let bin = Path::new(env!("CARGO_BIN_EXE_weir"));
    let src = "fn main[al: Alloc]() -> Int {\n    let a = arena[al]();\n    let m = &mut a;\n    let r: Ref[m] Int = alloc_ref(*m, 5);\n    *r\n}\n";
    std::fs::write(dir.join("main.w"), src).unwrap();
    let run = |args: &[&str]| kept_run(bin, dir.path(), &cache, args);
    let (code, out, err) = run(&["run", "main.w"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("value 5"));
    let args = ["build", "--emit-llvm", "main.w"];
    let warm = run(&args);
    assert_eq!(warm.0, 0, "{}", warm.2);
    assert_eq!(warm, kept_run(bin, dir.path(), &dir.join("cold"), &args));
}

/// A program a run or `weir test` refuses, or prints a warning for, keeps nothing: each run
/// checks it again and prints the same.
#[test]
fn a_refused_or_warned_program_keeps_nothing() {
    let dir = Scratch::new("cli-kept-refused");
    let cache = dir.join("cache").join("weir");
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    let programs = [
        (
            "refused.weir",
            "fn main() -> Int {\n    true\n}\n",
            false,
            "error",
        ),
        (
            "refused_test.weir",
            "#[test]\nfn t() {\n    let _x: Int = true;\n}\n",
            true,
            "error",
        ),
        (
            "warned.weir",
            "fn main() -> Int {\n    let unused = 1;\n    2\n}\n",
            false,
            "warning",
        ),
    ];
    for (name, src, test, said) in programs {
        let path = dir.join(name);
        std::fs::write(&path, src).expect("write");
        let (first, checked) = kept_in_process(&path, &cache, test);
        assert!(checked && first.1.contains(said), "{name}: {first:?}");
        assert_eq!(
            kept_in_process(&path, &cache, test),
            (first, true),
            "{name}"
        );
    }
    assert_eq!(entries(&dir.join("cache")), Vec::<PathBuf>::new());
}
