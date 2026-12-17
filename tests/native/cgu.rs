//! A change to code in one unit must reach the linked program without recompiling the rest.

use super::*;

#[test]
fn optimized_units_survive_a_local_edit_and_reject_a_damaged_object() {
    let dir = Scratch::new("cgu");
    let cache = dir.join("weir");
    let bin = dir.join("bin");
    // One large read-only value puts this over the split threshold without a long compile.
    let padding = "@w.not_a_call".repeat(165_000);
    let run = |n: i32| {
        let src = format!(
            "#[inline(never)]\nfn message() -> Str {{ \"{padding}\" }}\n\
             #[inline(never)]\nfn main() -> Int {{ if message() == \"x\" {{ 0 }} else {{ {n} }} }}\n"
        );
        std::fs::write(dir.join("main.weir"), src).unwrap();
        let build = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(dir.path())
            .env("XDG_CACHE_HOME", dir.path())
            .args(["build", "-O", "main.weir", "-o", "bin"])
            .output_within(TOOL_LIMIT)
            .expect("build");
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let out = Command::new(&bin)
            .env("WEIR_RT", "--report")
            .output_within(RUN_LIMIT)
            .unwrap();
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            format!("outcome: value {n}\ntrace: \n")
        );
        std::fs::read_dir(&cache)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| {
                p.file_name().unwrap().to_string_lossy().starts_with("cgu-")
                    && p.extension().is_some_and(|s| s == "o")
            })
            .collect::<BTreeSet<_>>()
    };
    let first = run(41);
    assert!(first.len() >= 2, "expected separate codegen units");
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
        .args(["build", "-O", "main.weir", "-o", "missing/bin"])
        .output_within(TOOL_LIMIT)
        .unwrap();
    assert_eq!(fail.status.code(), Some(7));
    assert!(String::from_utf8_lossy(&fail.stderr).contains("missing/bin"));
}
