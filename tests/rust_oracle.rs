//! The Rust oracle (docs/research/rust-oracle.md): every translated Rust borrow-checker and Miri
//! test under tests/rust-oracle/ keeps the class tests/rust-oracle/expected.tsv pins for it,
//! judged by `scripts/rust_oracle.py check` with this build's `weir`. A moved class is a verdict
//! or a monitor that changed on a program Rust judged: read the row, then re-bless with
//! `python3 scripts/rust_oracle.py bless` once the move is explained.

use std::path::Path;
use std::process::Command;

#[test]
fn rust_oracle_classes_hold() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let jobs = std::env::var("WEIR_TEST_JOBS").unwrap_or_else(|_| "4".to_string());
    let out = Command::new("python3")
        .current_dir(root)
        .args(["scripts/rust_oracle.py", "check", "--weir"])
        .arg(env!("CARGO_BIN_EXE_weir"))
        .args(["--jobs", &jobs])
        .output()
        .expect("run python3 scripts/rust_oracle.py");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{text}{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
