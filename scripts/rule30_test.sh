#!/usr/bin/env bash
# Rule 30's check at the build (build.rs; docs/agent/rules.md 30, decision 3859; seconds): the
# checkout's own build.rs in a scratch crate with this crate's optimized profiles. `--release` and
# `--profile gate` under CARGO_INCREMENTAL=1 fail naming the miscompile and decision 3859; the same
# builds under CARGO_INCREMENTAL=0 or unset, and a debug build under CARGO_INCREMENTAL=1, pass.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$here/target"
work=$(mktemp -d "$here/target/rule30-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
fail() { echo "rule30_test: $*" >&2; echo "--- output:" >&2; cat "$work/out" >&2; exit 1; }

# The std item index and the checked-facts fingerprint share the real build's inputs.
mkdir -p "$work/crate/src/stdlib"
cp "$here/build.rs" "$work/crate/build.rs"
cp "$here/src/stdlib/scan.rs" "$work/crate/src/stdlib/scan.rs"
cp "$here"/src/{prelude,stdlib,sha256}.rs "$work/crate/src/"
ln -s "$here/std" "$work/crate/std"
echo 'fn main() {}' >"$work/crate/src/main.rs"
cat >"$work/crate/Cargo.toml" <<'EOF'
[package]
name = "rule30-probe"
version = "0.1.0"
edition = "2024"

[workspace]

[profile.release]
incremental = false

[profile.gate]
inherits = "release"
incremental = false
EOF
build() {
    local inc=$1; shift
    if [ "$inc" = unset ]; then
        (cd "$work/crate" && env -u CARGO_INCREMENTAL RUSTC_WRAPPER= cargo build -q --offline "$@") >"$work/out" 2>&1
    else
        (cd "$work/crate" && CARGO_INCREMENTAL=$inc RUSTC_WRAPPER= cargo build -q --offline "$@") >"$work/out" 2>&1
    fi
}
for profile in --release "--profile gate"; do
    # shellcheck disable=SC2086
    if build 1 $profile; then fail "$profile under CARGO_INCREMENTAL=1 built"; fi
    grep -q 'CARGO_INCREMENTAL=1 miscompiles' "$work/out" && grep -q 'decision 3859' "$work/out" \
        || fail "$profile under CARGO_INCREMENTAL=1 failed without naming the miscompile and decision 3859"
    # shellcheck disable=SC2086
    build 0 $profile || fail "$profile under CARGO_INCREMENTAL=0 was refused"
    # shellcheck disable=SC2086
    build unset $profile || fail "$profile with CARGO_INCREMENTAL unset was refused"
done
build 1 || fail "a debug build under CARGO_INCREMENTAL=1 was refused"
echo "rule30_test: ok"
