#!/usr/bin/env bash
# Differential test of the kernel model (`kw`) against `weir` over generated programs
# (tests/generate.rs, seeds START..START+N, dumped with `WEIR_GEN_DUMP`). For each program
# inside the Kernel W fragment it compares `weir check`'s (rule, line) set over the user file
# with `kw`'s `check:` lines (verdict and exact set), tallies the proved checker check₂'s
# verdicts per proof level against weir's (reported classes, as in model/diff.sh), and flags a
# stuck run of a program `kw` or check₂ on some level accepts, and a release or backing run of
# a program weir and `kw` accept that `KW.check`'s walk never visits (`walk: unvisited`), as model
# bugs. A disagreement, a crashed `weir` or `kw`, a model bug, or no program inside the fragment
# fails the run.
# Disagreeing programs are copied to target/gen-diff-disagreements/. Judging is model/judge.sh's,
# shared with model/diff.sh.
#
#   model/gen-diff.sh [N=100000] [START=0]      or  just model-gen-diff N START
#   WEIR_GEN_FRAGMENT=1 model/gen-diff.sh …     the fragment's own generator, every program
#                                               inside (just model-frag-diff N START)
#   GEN_DIFF_DIR=<dir> model/gen-diff.sh        compares the `*.w` files of <dir> instead, as is
#   GEN_DIFF_JOBS=<j> (default nproc), GEN_DIFF_CHUNK=<seeds per dump> (default 50000)
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
export PATH="$HOME/.elan/bin:$PATH"
n=${1:-100000}
start=${2:-0}
jobs=${GEN_DIFF_JOBS:-$(nproc)}
chunk=${GEN_DIFF_CHUNK:-50000}
# shellcheck source=model/judge.sh
source "$root/model/judge.sh"

(cd "$root/model" && lake build kw)
(cd "$root" && RUSTC_WRAPPER= cargo build --release --quiet)
[[ -n ${GEN_DIFF_DIR:-} ]] || (cd "$root" && RUSTC_WRAPPER= cargo test --release --quiet --test generate --no-run)

export weir="${CARGO_TARGET_DIR:-$root/target}/release/weir"
[[ -x $weir ]] || { echo "gen-diff: no weir binary at $weir" >&2; exit 1; }
export kw="$root/model/.lake/build/bin/kw"
keep="$root/target/gen-diff-disagreements"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
rm -rf "$keep"
mkdir -p "$keep"

records="$tmp/records"
: >"$records"
generated=0
if [[ -n ${GEN_DIFF_DIR:-} ]]; then
    find "$GEN_DIFF_DIR" -name '*.w' -print0 | judge_files >>"$records"
    generated=$(find "$GEN_DIFF_DIR" -name '*.w' | wc -l)
else
    for ((s = start; s < start + n; s += chunk)); do
        m=$((start + n - s < chunk ? start + n - s : chunk))
        rm -rf "$tmp/progs"
        (cd "$root" && WEIR_GEN_DUMP="$tmp/progs" WEIR_GEN_N=$m WEIR_GEN_START=$s \
            RUSTC_WRAPPER= cargo test --release --quiet --test generate) >/dev/null
        find "$tmp/progs" -name '*.w' -print0 | judge_files >"$tmp/chunk"
        # Keep inside programs (the dump is deleted per chunk) under their seed name.
        while IFS=$'\037' read -r kind f _; do
            if [[ $kind == IN || $kind == FAIL ]]; then cp "$f" "$tmp/inside-$(basename "$f")"; fi
        done <"$tmp/chunk"
        sed "s|$tmp/progs/|$tmp/inside-|" "$tmp/chunk" >>"$records"
        generated=$((generated + m))
    done
fi

inside=0 parse=0 outside=0 weir_accepts=0 verdict=0 exact=0
declare -A reasons=()
disagreements=() bugs=() failures=()
note() { cp "$1" "$keep/$name"; }
while IFS=$'\037' read -r kind f want_ok got_ok same proofs run at want got prelude walk _; do
    name=$(basename "$f")
    name=${name#inside-}
    case $kind in
        PARSE) parse=$((parse + 1)) ;;
        OUT)
            outside=$((outside + 1))
            reasons[$want_ok]=$((${reasons[$want_ok]:-0} + 1))
            ;;
        FAIL)
            failures+=("$name: $want_ok")
            note "$f"
            ;;
        IN)
            inside=$((inside + 1))
            [[ $want_ok == accepts ]] && weir_accepts=$((weir_accepts + 1))
            if [[ $want_ok == "$got_ok" ]]; then
                verdict=$((verdict + 1))
            else
                disagreements+=("$name: verdict: weir $want_ok $want, kw $got_ok $got")
                note "$f"
            fi
            if [[ $same == 1 && $prelude == 0 ]]; then
                exact=$((exact + 1))
            elif [[ $want_ok == "$got_ok" ]]; then
                disagreements+=("$name: diagnostics: weir $want (+$prelude in prelude), kw $got")
                note "$f"
            fi
            tally_proofs "$name" "$want_ok" "$want" "$proofs"
            if accepted_stuck "$got_ok" "$proofs" "$run"; then
                bugs+=("$name: kw $got_ok, check₂ $proofs, run $run $at")
                note "$f"
            fi
            if walk_unvisited "$want_ok" "$got_ok" "$walk"; then
                bugs+=("$name: walk: $walk")
                note "$f"
            fi
            ;;
    esac
done <"$records"

echo "generated: $generated; inside the fragment: $inside ($weir_accepts weir-accepted); outside: $outside; parse errors: $parse"
echo "top reasons outside:"
# `awk` reads to the end: `sed 15q` closing early is a SIGPIPE to `sort`, exit 141 under pipefail.
for r in "${!reasons[@]}"; do printf '%8d  %s\n' "${reasons[$r]}" "$r"; done | sort -rn | awk 'NR <= 15'
echo "verdict agreement: $verdict/$inside"
echo "exact (rule, line) agreement: $exact/$inside"
print_proofs
if ((${#failures[@]})); then
    echo "FAILURES: a crashed weir or kw (${#failures[@]}), programs in $keep:"
    printf '  %s\n' "${failures[@]}"
fi
if ((${#disagreements[@]})); then
    echo "DISAGREEMENTS: KW.check and weir differ (${#disagreements[@]}), programs in $keep:"
    printf '  %s\n' "${disagreements[@]}"
fi
if ((${#bugs[@]})); then
    echo "MODEL BUGS: kw- or check₂-accepted programs reaching a stuck state, or walks missing a release or backing run (${#bugs[@]}):"
    printf '  %s\n' "${bugs[@]}"
fi
((inside > 0)) || { echo "gen-diff: no generated program inside the fragment; is $weir the checker?" >&2; exit 1; }
((${#failures[@]} + ${#disagreements[@]} + ${#bugs[@]} == 0))
