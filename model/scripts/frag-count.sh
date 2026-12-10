#!/usr/bin/env bash
# The refinement fragment's case count (research/w4-kernel.md §7): exports every corpus case with
# `weir kernel` (exit 2 = outside Kernel W, skipped) into a scratch directory, then counts the
# exports in `FragW4R ∧ DeclW3` (model/scripts/FragCount.lean), with the slice-planning widenings.
# `--list` also names the cases each widening adds. Needs `target/release/weir` built and the
# model's `KW.Refine.FragFacts` built (`lake build KW.Refine.FragFacts`).
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
export PATH="$HOME/.elan/bin:$PATH"
weir="${CARGO_TARGET_DIR:-$root/target}/release/weir"
[[ -x $weir ]] || { echo "frag-count: no weir binary at $weir" >&2; exit 1; }
out=$(mktemp -d "${TMPDIR:-/tmp}/frag-count.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/accept" "$out/reject"
for f in "$root"/tests/corpus/accept/*.w "$root"/tests/corpus/reject/*.w; do
    sub=$(basename "$(dirname "$f")")
    name=$(basename "$f" .w)
    if "$weir" kernel "$f" >"$out/$sub/$name.json" 2>/dev/null; then :; else rm -f "$out/$sub/$name.json"; fi
done
cd "$root/model"
lake env lean --run scripts/FragCount.lean "$out" "$@"
