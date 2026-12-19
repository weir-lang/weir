#!/bin/bash
# The rows R1-R10 of `weir check` (docs/research/check-scaling.md, decision 11017): instructions:u,
# the mean of `perf stat -r <runs>` (default 5) pinned to one cpu, one "row instructions exit
# program" line each. Read in the `measure` build (Cargo.toml); run the base and the tip on the
# same cpu. Each run starts from an empty per-user cache, so no row reads a check an earlier run
# kept (decision 15310). Usage: rows.sh <weir> <cpu> [runs], from anywhere; runs from the
# repository's root.
set -u
W=$(realpath "$1"); CPU=$2; RUNS=${3:-5}; cd "$(dirname "$(realpath "$0")")/../.." || exit 1
D=${TMPDIR:?set TMPDIR on disk}/check-rows; mkdir -p "$D"
export XDG_CACHE_HOME=$D/cache
printf 'fn main() {}\n' > "$D/r1.weir"
printf 'use std::net::{};\nfn main() {}\n' > "$D/r3.weir"
printf 'use std::task::{};\nfn main() {}\n' > "$D/r4.weir"
printf 'use std::fs::{};\nfn main() {}\n' > "$D/r5.weir"
row() {
  local name=$1 file=$2 rc n
  rm -rf "$XDG_CACHE_HOME"; "$W" check --format short "$file" >/dev/null 2>&1; rc=$?
  n=$(taskset -c "$CPU" perf stat -x, -e instructions:u -r "$RUNS" --pre "rm -rf $XDG_CACHE_HOME" \
    "$W" check --format short "$file" 2>&1 >/dev/null |
    awk -F, '/instructions/ {print $1}')
  printf '%s\t%s\t%s\t%s\n' "$name" "$n" "$rc" "$file"
}
row R1 "$D/r1.weir"
row R2 examples/hello.weir
row R3 "$D/r3.weir"
row R4 "$D/r4.weir"
row R5 "$D/r5.weir"
row R6 examples/http/evented.weir
row R7 examples/wc.weir
row R8 tests/std/codec_json.weir
row R9 examples/raft/search.weir
row R10 selfhost/roundtrip.weir
