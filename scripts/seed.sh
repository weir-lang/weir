#!/bin/sh
# scripts/seed.sh <weir> [<directory>]: this tree's `weir` from an earlier one, of a release or of
# your own, with no Rust, no clang and no C library: a POSIX shell, cmp, cp, mkdir and rm are all it
# calls. The result, one file, is <directory>/weir (target/seed/weir).
#
# The earlier one makes weir1, weir1 makes weir2, and weir2 makes weir3, which must be weir2 again: what
# is left of the earlier compiler is what it told the later ones, not its code. weir2 then checks the
# source it is made from. SEED_CHECK=0 leaves that out. WEIR_BACKEND=own: each is optimised by the
# toolchain's own backend, whether there is a clang or not.
set -eu
[ $# -ge 1 ] || { echo "usage: scripts/seed.sh <weir> [<directory>]" >&2; exit 2; }
tree=$(cd "$(dirname "$0")/.." && pwd)
from=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
out=${2:-$tree/target/seed}
rm -rf "$out/work"
mkdir -p "$out/work/tmp"
out=$(cd "$out" && pwd)
work=$out/work
main=selfhost/weir.weir
cd "$tree"

# Runs a `weir` with nothing of the caller's but the commit the result is named by.
alone() {
    env -i PATH=/none HOME="$work" XDG_CACHE_HOME="$work" TMPDIR="$work/tmp" WEIR_ROOT="$tree" \
        WEIR_COMMIT="${WEIR_COMMIT:-}" WEIR_BACKEND=own "$@"
}
# `makes <by> <name>`: one stage, whose words are shown only where it fails.
makes() {
    alone "$1" build --unchecked -O $main -o "$work/$2" 2>"$work/said" || { cat "$work/said" >&2; exit 1; }
    echo "$2: made by $1"
}

# The earlier one works with the std and the runtime it carries; the source may ask for what they have not.
if env -i PATH=/none HOME="$work" XDG_CACHE_HOME="$work" TMPDIR="$work/tmp" WEIR_BACKEND=own \
    "$from" build --unchecked -O $main -o "$work/weir1" 2>"$work/said"; then
    echo "weir1: made by $from"
else
    makes "$from" weir1
fi
makes "$work/weir1" weir2
if [ "${SEED_CHECK:-1}" != 0 ]; then
    alone "$work/weir2" check --format short $main >"$work/check" 2>&1 &
    check=$!
fi
makes "$work/weir2" weir3
cmp "$work/weir2" "$work/weir3" || { echo "seed: weir2 and weir3 differ" >&2; exit 1; }
if [ -n "${check:-}" ]; then
    wait "$check" || { grep 'error' "$work/check" >&2; echo "seed: weir2 refuses its own source" >&2; exit 1; }
fi
alone "$work/weir2" pack "$work/weir2" "$out/weir.new"
mv "$out/weir.new" "$out/weir"
[ -n "${SEED_KEEP:-}" ] || rm -rf "$work"
echo "seed: $out/weir"
