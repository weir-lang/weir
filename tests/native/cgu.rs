//! A change to code in one unit must reach the linked program without recompiling the rest.

use super::*;

/// `weir build -O` of a program returning `n` beside one read-only value `reps` times 13 bytes
/// long, which sizes the IR without a long compile, then runs it: the unit objects in the cache.
fn build(dir: &Scratch, reps: usize, n: i32) -> BTreeSet<PathBuf> {
    let padding = "@w.not_a_call".repeat(reps);
    let src = format!(
        "#[inline(never)]\nfn message() -> Str {{ \"{padding}\" }}\n\
         #[inline(never)]\nfn main() -> Int {{ if message() == \"x\" {{ 0 }} else {{ {n} }} }}\n"
    );
    std::fs::write(dir.join("main.weir"), src).unwrap();
    let build = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(dir.path())
        .env("XDG_CACHE_HOME", dir.path())
        // By name, so a mutation pass's recording sees what a kept build reaches.
        .env("WEIR_CHECK_CACHE", "1")
        .args(["build", "-O", "main.weir", "-o", "bin"])
        .output_within(TOOL_LIMIT)
        .expect("build");
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let out = Command::new(dir.join("bin"))
        .env("WEIR_RT", "--report")
        .output_within(RUN_LIMIT)
        .unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        format!("outcome: value {n}\ntrace: \n")
    );
    std::fs::read_dir(dir.join("weir"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| {
            p.file_name().unwrap().to_string_lossy().starts_with("cgu-")
                && p.extension().is_some_and(|s| s == "o")
        })
        .collect()
}

#[test]
fn optimized_units_survive_a_local_edit_and_reject_a_damaged_object() {
    let dir = Scratch::new("cgu");
    // 2.1 MB of IR: two units of 1 MiB.
    let run = |n: i32| build(&dir, 165_000, n);
    let first = run(41);
    assert_eq!(first.len(), 2, "expected two codegen units");
    let edited = run(42);
    assert_eq!(
        edited.len(),
        first.len() + 1,
        "only the edited unit changed"
    );
    let damaged = edited.difference(&first).next().unwrap();
    std::fs::write(damaged, b"torn").unwrap();
    assert_eq!(run(42), edited);
    assert_eq!(run(41), edited);
    // A complete object list still has to link at this invocation's destination.
    let fail = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(dir.path())
        .env("XDG_CACHE_HOME", dir.path())
        .env("WEIR_CHECK_CACHE", "1")
        .args(["build", "-O", "main.weir", "-o", "missing/bin"])
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(fail.status.code(), Some(7));
    assert!(String::from_utf8_lossy(&fail.stderr).contains("missing/bin"));
}

#[test]
fn a_program_under_two_units_of_ir_compiles_whole() {
    let dir = Scratch::new("cgu-whole");
    // 1.5 MB of IR.
    assert_eq!(build(&dir, 115_000, 41), BTreeSet::new());
}
