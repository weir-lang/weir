//! `weir fmt` (surface.md §14) over every surface file, `tests/surface/**` and `examples/`: the
//! formatter is idempotent, changes no token but a list's trailing comma, keeps every comment
//! in order, and preserves meaning (the elaborated Core W, the verdict and the rules reported).
//! Every `.weir` file of the repository under `CANONICAL` (`examples/`, `std/`, `tests/std/` …),
//! every ` ```weir ` block of docs/tutorial.md and docs/idioms.md, and every doc test of a
//! `.weir` file (`weir::doc::doctest`) is canonical (docs/core-examples.md's blocks are Core W,
//! which has no formatter); every other directory holding one is in `NOT_CANONICAL` with its
//! reason.

mod common;

use std::path::{Path, PathBuf};

use weir::package::FsLoader;
use weir::surface::read::format::{diff, format};

fn surface_files() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface");
    let mut files = Vec::new();
    for dir in ["accept", "reject"] {
        files.extend(common::case_files_ext(&root, dir, "weir"));
    }
    files.extend(common::surface_example_files());
    files
}

/// Why formatting the file at `path` breaks an invariant (`common::fmt::breaks`).
fn check(path: &Path) -> Result<Option<bool>, String> {
    let src = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    common::fmt::breaks(&path.to_string_lossy(), &src, &FsLoader)
}

/// `tests/fmt/layout.weir`, written against every layout rule and with comments in awkward
/// places, formats to exactly `layout.formatted.weir`.
#[test]
fn layout_fixture() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fmt");
    let src = std::fs::read_to_string(dir.join("layout.weir")).expect("read fixture");
    let want = std::fs::read_to_string(dir.join("layout.formatted.weir")).expect("read fixture");
    let got = format(&src).expect("the fixture parses");
    if let Some(d) = diff("layout.formatted.weir", "formatted", &want, &got) {
        panic!("layout.formatted.weir is not what layout.weir formats to:\n{d}");
    }
    for f in ["layout.weir", "layout.formatted.weir"] {
        assert_eq!(
            check(&dir.join(f)),
            Ok(Some(f == "layout.formatted.weir")),
            "{f}"
        );
    }
}

#[test]
fn every_surface_file() {
    let files = surface_files();
    assert!(!files.is_empty());
    let results = common::par_map(&files, |p| check(p));
    let mut failures = Vec::new();
    let (mut canonical, mut refused) = (0, 0);
    for (p, r) in files.iter().zip(results) {
        match r {
            Ok(Some(true)) => canonical += 1,
            Ok(Some(false)) => {}
            Ok(None) => refused += 1,
            Err(e) => failures.push(format!("FAIL {}: {e}", p.display())),
        }
    }
    println!(
        "fmt: {} files, {canonical} already canonical, {refused} refused (S-Parse)",
        files.len()
    );
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The directories whose `.weir` files are in the canonical layout: what a reader copies or a
/// program is written from is what `weir fmt` writes.
const CANONICAL: &[&str] = &[
    "bench",
    "examples",
    "playground/landing",
    "selfhost",
    "std",
    "tests/examples-extra",
    "tests/native",
    "tests/readme",
    "tests/rust-oracle",
    "tests/selfhost_elab",
    "tests/selfhost_native",
    "tests/sql",
    "tests/std",
    "tests/taste",
    "wgrep",
];

/// The directories holding `.weir` files that are not canonical, each with its reason.
const NOT_CANONICAL: &[(&str, &str)] = &[
    (
        "tests/cli",
        "fixtures whose expected outputs pin their layout's lines and columns",
    ),
    (
        "tests/fmt",
        "the layout fixture, written off the layout on purpose",
    ),
    (
        "tests/selfhost_tool",
        "what the self-hosted `weir` is run on: files to lay out, that do not parse",
    ),
    (
        "tests/surface",
        "the surface corpus: its cases hold the layouts and parse errors they test; \
         `every_surface_file` holds the formatter's invariants over them",
    ),
];

/// Every `.weir` file in a `CANONICAL` directory is what `weir fmt` writes, and every other
/// one is in a `NOT_CANONICAL` directory, so a new directory of programs is placed, not skipped.
/// The files are the ones git tracks or could track (`common::fmt::repository_files`).
#[test]
fn weir_files_are_canonical() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = common::fmt::repository_files(root);
    let under = |p: &Path, dir: &str| p.strip_prefix(root).is_ok_and(|r| r.starts_with(dir));
    let mut failures = Vec::new();
    let mut canonical = Vec::new();
    for p in files {
        if CANONICAL.iter().any(|d| under(&p, d)) {
            canonical.push(p);
        } else if !NOT_CANONICAL.iter().any(|(d, _)| under(&p, d)) {
            let name = p.strip_prefix(root).unwrap_or(&p).display().to_string();
            failures.push(format!(
                "{name} is in no directory of CANONICAL or NOT_CANONICAL (tests/fmt.rs)"
            ));
        }
    }
    for dir in CANONICAL {
        assert!(
            canonical.iter().any(|p| under(p, dir)),
            "no .weir file under {dir}"
        );
    }
    let results = common::par_map(&canonical, |p| {
        let name = p.strip_prefix(root).unwrap_or(p).display().to_string();
        let src = std::fs::read_to_string(p).expect("read program");
        match format(&src) {
            Ok(text) => diff(&name, &format!("{name} (formatted)"), &src, &text)
                .map(|d| format!("{name} is not canonical (`weir fmt --write {name}`):\n{d}")),
            Err(e) => Some(format!("{name} does not parse: {e:?}")),
        }
    });
    failures.extend(results.into_iter().flatten());
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Every ` ```weir ` and ` ```weir <path> ` block of docs/tutorial.md parses and is in the
/// canonical layout, so a reader who copies a lesson copies `weir fmt`'s layout. None is skipped:
/// every block is a whole file (a program or a module), never a fragment.
#[test]
fn tutorial_blocks_are_canonical() {
    doc_blocks_are_canonical("docs/tutorial.md");
}

/// docs/idioms.md likewise: an idiom is shown in the layout it is written in.
#[test]
fn idiom_blocks_are_canonical() {
    doc_blocks_are_canonical("docs/idioms.md");
}

/// The agent skill's pages likewise.
#[test]
fn skill_blocks_are_canonical() {
    for page in common::SKILL_PAGES {
        doc_blocks_are_canonical(page);
    }
}

fn doc_blocks_are_canonical(doc: &str) {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(doc))
        .unwrap_or_else(|e| panic!("read {doc}: {e}"));
    let lines: Vec<&str> = text.lines().collect();
    let (mut blocks, mut failures) = (0, Vec::new());
    let mut i = 0;
    while i < lines.len() {
        let Some((info, body, end)) = common::fence(&lines, i) else {
            i += 1;
            continue;
        };
        if info == "weir" || info.starts_with("weir ") {
            blocks += 1;
            let src = body + "\n";
            let name = format!("{doc}:{}", i + 1);
            match format(&src) {
                Ok(text) => {
                    if let Some(d) = diff(&name, "formatted", &src, &text) {
                        failures.push(format!("block at {name} is not canonical:\n{d}"));
                    }
                }
                Err(e) => failures.push(format!("block at {name} does not parse: {e:?}")),
            }
        }
        i = end;
    }
    assert!(blocks > 0, "no ```weir blocks in {doc}");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Every doc test of the repository's `.weir` files (a ` ```weir ` block of a doc comment,
/// `weir::doc::doctest`) is in the canonical layout: a reader copies an example out of the
/// reference as `weir fmt` writes it. tests/selfhost_tool's are there to be told of.
#[test]
fn doc_tests_are_canonical() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut failures = Vec::new();
    for p in common::fmt::repository_files(root) {
        if p.starts_with(root.join("tests/selfhost_tool")) {
            continue;
        }
        let src = std::fs::read_to_string(&p).expect("read program");
        let file = p.strip_prefix(root).unwrap_or(&p).display().to_string();
        for t in weir::doc::doctest::tests(&src, "") {
            let name = format!("{file}:{}", t.line);
            match format(&t.program) {
                Ok(text) => {
                    if let Some(d) = diff(&name, "formatted", &t.program, &text) {
                        failures.push(format!("doc test at {name} is not canonical:\n{d}"));
                    }
                }
                Err(e) => failures.push(format!("doc test at {name} does not parse: {e:?}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
