#!/usr/bin/env bash
# `just certify <file>`: whether the proved checker check₂ certifies a program never stuck
# (docs/research/certify.md). `weir kernel <file>` exports the program to the Lean model and
# `kw --certify` runs `KW.Certify.certify` on it, printing `certified: <fragment> (<theorem>)`, for
# which `KW.Soundness.certify_sound` gives `NeverStuck` (model/KW/Soundness/Certify.lean), or
# `not certified: <first reason>`; a program outside Kernel W prints `not certified: outside Kernel
# W: <weir kernel's reason>`. Builds the release `weir` and `kw` first (both quiet when current).
# Exit 0 certified, 1 not certified, 2 on a setup failure (no Lean, a build failing, a file
# `weir kernel` cannot read).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
[[ $# -eq 1 ]] || { echo "usage: just certify <file.w|file.weir>" >&2; exit 2; }
# `weir kernel` exits 2 for a missing file as for a program outside Kernel W (1 for a parse
# error), so a missing file is refused here first.
[[ -f $1 ]] || { echo "certify: no file $1" >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null || { echo "certify: no Lean toolchain (lake) on PATH or in ~/.elan/bin: install elan (model/README.md)" >&2; exit 2; }
(cd "$root/model" && lake build kw >/dev/null) || { echo "certify: lake build kw failed" >&2; exit 2; }
(cd "$root" && RUSTC_WRAPPER= cargo build --release --quiet) || { echo "certify: cargo build --release failed" >&2; exit 2; }
weir="${CARGO_TARGET_DIR:-$root/target}/release/weir"
kw="$root/model/.lake/build/bin/kw"
json=$(mktemp) err=$(mktemp)
trap 'rm -f "$json" "$err"' EXIT
rc=0
"$weir" kernel "$1" >"$json" 2>"$err" || rc=$?
case $rc in
    0) "$kw" --certify <"$json" ;;
    2) echo "not certified: outside Kernel W: $(head -1 "$err")"; exit 1 ;;
    *) cat "$err" >&2; echo "certify: weir kernel $1 failed (exit $rc)" >&2; exit 2 ;;
esac
