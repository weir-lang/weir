//! The native-compilability contract: every program of the tree that `weir check` accepts
//! lowers natively, but those `KNOWN_REFUSALS` lists. The sets: the examples and the landing
//! page's samples (`common::example_files`), bench, the self-hosted front end and the native
//! suite's own fixtures; the corpus', tests/std's and the surface cases' programs are lowered,
//! built and run by their differentials (tests/native.rs). Lowering is where `weir build`
//! refuses (`native::emit_llvm`, exit 2), so each program is checked and lowered once, no binary
//! built; a file with no `main` is a module some program loads, and is not loaded alone. A
//! landing lowers the self-hosted programs, whose checks take minutes, as it runs the other sets
//! (`Landing`).

use std::path::{Path, PathBuf};

use weir::native::{self, EmitOpts, Target};

use super::common::{self, par_map};
use super::{covered, file_analysis};

/// The programs `weir build` refuses though `weir check` accepts them, by path, each with the
/// start of its refusal and why lowering cannot do better yet. The list only shrinks: a
/// program listed that lowers fails the test as an unlisted refusal does.
const KNOWN_REFUSALS: &[(&str, &str, &str)] = &[
    (
        "tests/native/lower/recursive_guard_capturing.w",
        "an indirect call supplying a closure's capability another handler",
        "a guard that recurses on a literal capturing the callback it was handed supplies it \
         another handler at each depth, and lowering has one function for them all",
    ),
    (
        "tests/native/callback_capturing_grows.weir",
        "an indirect call of a closure with capability parameters",
        "a literal capturing the callback its generic was handed, at each level of the \
         generic's recursion, needs a function per depth; the unspecialised instance's \
         indirect call would supply the root's handler (decisions 1780, 14644)",
    ),
    (
        "tests/native/with_body_calls_recursive_closure.weir",
        "`main` would suspend where a `with` passes on a suspension of its body",
        "a `with` body calls a closure calling the recursion still being lowered, which may \
         suspend as far as lowering knows (decisions 10096, 10098)",
    ),
    (
        "tests/native/with_body_calls_recursive_closure_clause.weir",
        "`main` would suspend where a `with` passes on a suspension of its body",
        "as with_body_calls_recursive_closure.weir, in a handler's clause",
    ),
    (
        "tests/native/with_body_calls_recursive_closure_in_closure.weir",
        "`main` would suspend where a `with` passes on a suspension of its body",
        "as with_body_calls_recursive_closure.weir, in a closure",
    ),
];

/// Every `.weir` and `.w` file under `dir`, recursively, sorted.
fn programs_under(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.map(|e| e.expect("entry").path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            programs_under(&p, out);
        } else if p.extension().is_some_and(|x| x == "weir" || x == "w") {
            out.push(p);
        }
    }
}

#[test]
fn checked_programs_lower() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = common::example_files("weir");
    files.extend(common::example_files("w"));
    for dir in ["bench", "tests/native"] {
        programs_under(&root.join(dir), &mut files);
    }
    // Each takes gigabytes: `WEIR_TEST_SMALL_HOST` leaves them out, as CI's 16 GB runner does.
    if std::env::var_os("WEIR_TEST_SMALL_HOST").is_none() {
        let mut selfhost = Vec::new();
        programs_under(&root.join("selfhost"), &mut selfhost);
        files.extend(covered(selfhost));
    }
    files.sort();
    files.dedup();
    // First what takes longest, the self-hosted compiler's programs: one started last runs on
    // alone at the suite's end.
    let selfhost = root.join("selfhost");
    files.sort_by_key(|f| !f.starts_with(&selfhost));
    let isa = native::target_isa(Target::HOST).expect("the host's instructions");
    // Per file: its path from the root, and its refusal when `weir check` accepts it and
    // lowering refuses it (`None` when it is rejected or lowers).
    let results: Vec<(String, Option<String>, bool)> = par_map(&files, |path| {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let src = std::fs::read_to_string(path).expect("read program");
        if !(src.lines()).any(|l| l.starts_with("fn main") || l.starts_with("pub fn main")) {
            return (rel, None, false);
        }
        let an = file_analysis(path, &src);
        let Some(checked) = an.accepted() else {
            return (rel, None, false);
        };
        let opts = EmitOpts {
            isa,
            ..EmitOpts::new(an.sources())
        };
        let refused = native::emit_llvm(&checked, opts).err().map(|o| o.what);
        (rel, refused, true)
    });
    let lowered = results.iter().filter(|r| r.2 && r.1.is_none()).count();
    assert!(
        lowered >= 250,
        "the sets are there: {lowered} programs lowered"
    );
    let mut failures = Vec::new();
    for (rel, refused, _) in &results {
        let known = KNOWN_REFUSALS.iter().find(|(p, ..)| p == rel);
        match (refused, known) {
            (None, None) => {}
            (Some(what), Some((_, class, _))) if what.starts_with(class) => {}
            (Some(what), _) => failures.push(format!("{rel}: refused: {what}")),
            (None, Some(_)) => failures.push(format!(
                "{rel}: lowers now; delete its KNOWN_REFUSALS entry"
            )),
        }
    }
    for (p, ..) in KNOWN_REFUSALS {
        if !results.iter().any(|r| r.0 == *p) {
            failures.push(format!("{p}: listed in KNOWN_REFUSALS, not in the sets"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
