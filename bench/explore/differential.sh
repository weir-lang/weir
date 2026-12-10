#!/usr/bin/env bash
# The interpreter's differential (round r12172): runs two `weir` binaries over the same programs
# with `weir run`, `weir run --trace-steps` (at most 1,000,000 fuel, its trace being a line a
# step), `weir explore --max-paths 200` at `--jobs` 1 and 3, `weir explore --sample 7
# --max-paths 60` and, for a file with a `#[test]`, `weir test`, each in a fresh scratch
# directory and the simulated world (`WEIR_DEVICE=sim`: the host's clock, entropy and inode
# numbers differ between two runs of one binary), and fails on any byte of difference in
# stdout, stderr or exit code. Reject cases and tests/por/'s inputs run `--unchecked`, as the
# corpus harness runs them.
#   bash bench/explore/differential.sh <base-weir> <tip-weir>   (from the repository root)
#   EVERY=n (default 1): only every nth program of each list, for a quick pass between steps
#   JOBS=n (default 4): programs at once. Run it under the round's memory cap: explorations
#   copy run state.
set -euo pipefail

if [ "${1:-}" = --one ]; then
    base=$2 tip=$3 kind=$4 file=$5
    flags=()
    case $kind in reject | por) flags=(--unchecked) ;; esac
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    modes=(run trace explore explore3 sample)
    grep -q '#\[test\]' "$file" && modes+=(test)
    for mode in "${modes[@]}"; do
        case $mode in
        run) args=(run "${flags[@]}" "$file") ;;
        trace) args=(run "${flags[@]}" --trace-steps --max-fuel 1000000 "$file") ;;
        explore) args=(explore "${flags[@]}" --jobs 1 --max-paths 200 "$file") ;;
        explore3) args=(explore "${flags[@]}" --jobs 3 --max-paths 200 "$file") ;;
        sample) args=(explore "${flags[@]}" --sample 7 --max-paths 60 "$file") ;;
        test) args=(test "$file") ;;
        esac
        for side in base tip; do
            bin=$base
            [ $side = tip ] && bin=$tip
            dir=$scratch/$side
            rm -rf "$dir"
            mkdir -p "$dir"
            code=0
            (cd "$dir" && WEIR_DEVICE=sim exec "$bin" "${args[@]}") >"$scratch/$side.out" 2>"$scratch/$side.err" </dev/null || code=$?
            printf '%s %s %s\n' "$code" "$(cksum <"$scratch/$side.out")" "$(cksum <"$scratch/$side.err")" >"$scratch/$side.sum"
        done
        if ! cmp -s "$scratch/base.sum" "$scratch/tip.sum"; then
            echo "DIFF $mode $kind $file: base $(cat "$scratch/base.sum"), tip $(cat "$scratch/tip.sum")"
        fi
    done
    exit 0
fi

base=$(realpath "$1")
tip=$(realpath "$2")
every=${EVERY:-1}
root=$(pwd)
list() { # kind, dir, extension
    find "$root/$2" -maxdepth 1 -name "*.$3" | sort | awk -v k="$1" -v n="$every" 'NR % n == 0 { print k, $0 }'
}
{
    list accept tests/corpus/accept w
    list reject tests/corpus/reject w
    list accept tests/surface/accept weir
    list accept tests/surface/accept/generic weir
    list reject tests/surface/reject weir
    list std tests/std weir
    list por tests/por w
    for d in examples/core tests/examples-extra; do list example "$d" w; done
    for d in examples examples/bugs examples/http examples/bank examples/kvstore examples/durable \
        examples/raft examples/ffi/sqlite playground/landing tests/examples-extra; do
        list example "$d" weir
    done
} >"${TMPDIR:-/tmp}/differential.list"
n=$(wc -l <"${TMPDIR:-/tmp}/differential.list")
out=$(xargs -P "${JOBS:-4}" -L 1 bash "$0" --one "$base" "$tip" <"${TMPDIR:-/tmp}/differential.list")
if [ -n "$out" ]; then
    echo "$out"
    echo "differential: $(grep -c '^DIFF' <<<"$out") differences over $n programs"
    exit 1
fi
echo "differential: $n programs, no difference"
