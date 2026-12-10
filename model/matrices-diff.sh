#!/usr/bin/env bash
# Differential test of the kernel model (`kw`) against `weir` over the route matrices
# (tests/matrices/list.txt, scripts/matrices.py): every matrix program inside the Kernel W fragment
# is judged as model/diff.sh judges a corpus case (model/judge.sh's `judge_one`), and its run is
# compared with weir's own, the monitors as the oracle. Per program it compares
#   verdict      weir's and `kw`'s checks accept or reject alike;
#   diagnostics  same verdict, the same (rule, line) set over the user file;
#   run          `kw`'s run (checked where `kw` accepts, else unchecked: judge.sh's) against weir's
#                unchecked run: the first monitor `weir explore --unchecked` fires on any path
#                (`kw` runs the first stuck path of its own exploration too), else the default path's
#                `weir run --unchecked` outcome. Where both checks accept the outcome is compared
#                whole, as model/diff.sh compares an accept case's; elsewhere on its category
#                (`outcome`, `violation <monitor>`, `inconclusive`, `ill-formed`), as for a reject
#                case's `UNCHECKED` line, since the model runs a rejected program on reduced fuel.
#                A run in which weir's fires a monitor the model does not have (model/diff.sh's
#                `unmodelled`, empty since Kernel W mirrors `noalias`) is not compared, only counted;
#   stuck        `kw` or check₂ on some proof level accepts a program whose run is stuck (a model
#                bug, or a hole weir shares: model/judge.sh `accepted_stuck`);
#   walk         a release or backing run `KW.check`'s walk never visits (`walk_unvisited`);
#   fail         a crashed `weir` or `kw` (judge.sh's `FAIL` record);
#   excl         `kw` accepts a program on whose default path a gating reading of `ExclInv` (`kw
#                --excl-inv`, `KW.ExclRun.Reading.gates`) fails: judge.sh `excl_report`, as model/diff.sh.
#                Never pinned: each fails the run.
# A program that does not parse fails `scripts/matrices.py emit` before any judgement (decision
# 8220); one `weir kernel` alone cannot parse is counted, never a disagreement.
# model/matrix-disagreements.txt pins the known ones, `matrix program aspect class decision` a row:
# a disagreement it does not list fails the run, and so does a listed one that no longer occurs
# (the fix retires its row), as tests/matrices/known-holes.txt does for the matrices' holes. A row of
# class `unclassified` fails too: `MODEL_MATRICES_PIN=1` rewrites the file from this run, keeping
# each surviving row's class and decision and writing a new one as `unclassified -`, to be classed
# by hand.
#
#   model/matrices-diff.sh [name…]      or  just model-matrices-diff [name…]
#   MODEL_MATRICES_JOBS=<j> (default nproc). Every program judged, with its weir run, goes to
#   target/model-matrices/records.txt; the programs stay under target/model-matrices/emit/.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
export PATH="$HOME/.elan/bin:$PATH"
jobs=${MODEL_MATRICES_JOBS:-$(nproc)}
# shellcheck source=model/judge.sh
source "$root/model/judge.sh"

(cd "$root/model" && lake build kw)
(cd "$root" && RUSTC_WRAPPER= cargo build --release --quiet)

export weir="${CARGO_TARGET_DIR:-$root/target}/release/weir"
[[ -x $weir ]] || { echo "model-matrices-diff: no weir binary at $weir" >&2; exit 1; }
export kw="$root/model/.lake/build/bin/kw" excl_inv=1
out="$root/target/model-matrices"
emit="$out/emit"
pin="$root/model/matrix-disagreements.txt"
rm -rf "$emit"
mkdir -p "$out"
WEIR="$weir" python3 "$root/scripts/matrices.py" emit "$emit" "$@" >/dev/null
mapfile -t mats < <(find "$emit" -mindepth 1 -maxdepth 1 -type d -printf '%f\n' | LC_ALL=C sort)

# weir_run <file>: weir's unchecked run of a program, in `kw`'s categories: the first monitor any
# explored path fires (`kw`'s 1024 paths), else the default path's outcome (`outcome: halt "m" at
# 7:27` without its place). 120 s a command, the matrices' bound; `timeout` when one ran out. An
# `explore` that died (a panic's 101, a signal's 125 and up) is run once more, then reported as
# `fail`, never read as "no monitor fired": beside a landing's other steps one did (decision 12683).
weir_run() {
    local f=$1 o first st try
    for try in 1 2; do
        st=0
        o=$(cd "$(dirname "$f")" && timeout 120 "$weir" explore --unchecked --jobs 1 --max-paths 1024 \
            "$(basename "$f")" 2>&1) || st=$?
        [[ $st -eq 124 ]] && { echo timeout; return; }
        [[ $st -eq 101 || $st -ge 125 ]] || break
        [[ $try -eq 2 ]] && { echo "fail: explore exit $st"; return; }
    done
    first=$(grep -o -m1 'violation\[[a-z-]*\]' <<<"$o" || true)
    if [[ -n $first ]]; then
        first=${first#violation[}
        echo "violation ${first%]}"
        return
    fi
    o=$(cd "$(dirname "$f")" && timeout 120 "$weir" run --unchecked "$(basename "$f")" 2>&1) ||
        [[ $? -ne 124 ]] || { echo timeout; return; }
    first=$(sed -n '1p' <<<"$o")
    case $first in
        "outcome: inconclusive"*) echo inconclusive ;;
        "outcome: "*) sed -e 's/^outcome: /outcome /' -e 's/ at [^ ]*:[0-9]*:[0-9]*$//' -e 's/ at [0-9]*:[0-9]*$//' <<<"$first" ;;
        "ill-formed"*) echo ill-formed ;;
        # The default path fires a monitor no explored path reported: the same category.
        "violation["*) first=${first#violation[}; echo "violation ${first%%]*}" ;;
        *) echo "other: $first" ;;
    esac
}
export -f weir_run

records="$out/records.txt"
find "$emit" -type f \( -name '*.w' -o -name '*.weir' \) -print0 | judge_files >"$records.judge"
# weir's run of every program inside, beside its record.
awk -F'\037' '$1 == "IN" { printf "%s%c", $2, 0 }' "$records.judge" |
    xargs -0 -P "$jobs" -n 16 bash -c 'for f; do printf "%s\037%s\n" "$f" "$(weir_run "$f")"; done' _ |
    LC_ALL=C sort -t $'\037' -k1,1 >"$records.run"
declare -A wrun=()
while IFS=$'\037' read -r f r; do wrun[$f]=$r; done <"$records.run"

category() {
    case $1 in
        outcome*) echo outcome ;;
        *) echo "$1" ;;
    esac
}

# Monitors weir has and Kernel W's semantics does not (model/diff.sh's list, decision 7970): none.
unmodelled=()
declare -A seen=() inside_by=() programs_by=()
total=0 inside=0 outside=0 parse=0 exact=0 verdict=0 run_ok=0 unmod=0
now=()
add() { now+=("$1 $2 $3"); seen["$1 $2 $3"]=1; }
: >"$records"
while IFS=$'\037' read -r kind f want_ok got_ok same proofs got_run at want got prelude walk excl excl_gate; do
    rel=${f#"$emit/"}
    m=${rel%%/*} name=${rel#*/}
    total=$((total + 1))
    programs_by[$m]=$((${programs_by[$m]:-0} + 1))
    case $kind in
        PARSE)
            parse=$((parse + 1))
            continue
            ;;
        OUT)
            outside=$((outside + 1))
            continue
            ;;
        FAIL)
            add "$m" "$name" fail
            printf '%s\t%s\tfail: %s\n' "$m" "$name" "$want_ok" >>"$records"
            continue
            ;;
    esac
    inside=$((inside + 1))
    inside_by[$m]=$((${inside_by[$m]:-0} + 1))
    w=${wrun[$f]:-missing}
    printf '%s\t%s\tweir %s %s run %s\tkw %s %s run %s %s\tproofs %s\twalk %s\texcl %s\texcl-gate %s\n' \
        "$m" "$name" "$want_ok" "$want" "$w" "$got_ok" "$got" "$got_run" "$at" "$proofs" "$walk" \
        "$excl" "$excl_gate" >>"$records"
    excl_tally "$m/$name" "$got_ok" "$excl" "$excl_gate"
    if [[ $want_ok == "$got_ok" ]]; then
        verdict=$((verdict + 1))
    else
        add "$m" "$name" verdict
    fi
    if [[ $same == 1 && $prelude == 0 ]]; then
        exact=$((exact + 1))
    elif [[ $want_ok == "$got_ok" ]]; then
        add "$m" "$name" diagnostics
    fi
    if [[ $want_ok == accepts && $got_ok == accepts ]]; then a=$w b=$got_run; else a=$(category "$w") b=$(category "$got_run"); fi
    # A monitor Kernel W has no stuck state for (model/diff.sh's `unmodelled`) fired in weir's run:
    # the run is not compared, and the program is counted.
    if [[ $a == violation* && " ${unmodelled[*]} " == *" ${a#violation } "* ]]; then
        unmod=$((unmod + 1))
    elif [[ $a == "$b" ]]; then
        run_ok=$((run_ok + 1))
    else
        add "$m" "$name" run
    fi
    if accepted_stuck "$got_ok" "$proofs" "$got_run"; then add "$m" "$name" stuck; fi
    if walk_unvisited "$want_ok" "$got_ok" "$walk"; then add "$m" "$name" walk; fi
done <"$records.judge"
rm -f "$records.judge" "$records.run"

# A program `weir kernel` cannot parse is the matrix's own fault, not a disagreement: counted, as
# model/diff.sh counts a case's (emit has already refused one `weir check` cannot parse).
echo "matrix programs: $total; inside the fragment: $inside; outside: $outside; parse errors: $parse"
for m in "${mats[@]}"; do
    [[ -n ${inside_by[$m]:-} ]] && printf '  %-24s %6d inside of %d\n' "$m" "${inside_by[$m]}" "${programs_by[$m]:-0}"
done
echo "verdict agreement: $verdict/$inside"
echo "exact (rule, line) agreement: $exact/$inside"
echo "run agreement: $run_ok/$((inside - unmod)); runs not compared, a monitor the model does not have (${unmodelled[*]}) fired in weir's: $unmod"

# The pinned disagreements of the matrices this run emitted.
declare -A pinned=() klass=()
while read -r m name aspect cls dec _; do
    [[ -z $m || $m == \#* ]] && continue
    [[ " ${mats[*]} " == *" $m "* ]] || continue
    pinned["$m $name $aspect"]=1
    klass["$m $name $aspect"]="$cls $dec"
done <"$pin"
unlisted=() stale=() unclassified=()
declare -A per_class=()
for k in "${now[@]}"; do
    if [[ -z ${pinned[$k]:-} ]]; then
        unlisted+=("$k")
    else
        c=${klass[$k]}
        per_class[$c]=$((${per_class[$c]:-0} + 1))
        [[ $c == unclassified* ]] && unclassified+=("$k")
    fi
done
for k in "${!pinned[@]}"; do [[ -n ${seen[$k]:-} ]] || stale+=("$k"); done

if [[ -n ${MODEL_MATRICES_PIN:-} ]]; then
    {
        sed -n '/^#/p' "$pin"
        {
            # Rows of matrices this run did not emit stay as they are.
            while read -r m rest; do
                [[ -z $m || $m == \#* ]] && continue
                [[ " ${mats[*]} " == *" $m "* ]] || echo "$m $rest"
            done <"$pin"
            for k in "${now[@]}"; do echo "$k ${klass[$k]:-unclassified -}"; done
        } | LC_ALL=C sort
    } >"$pin.new"
    mv "$pin.new" "$pin"
    echo "model/matrix-disagreements.txt re-pinned: ${#unlisted[@]} rows added, ${#stale[@]} removed"
    unlisted=() stale=()
fi

echo "known disagreements by class (model/matrix-disagreements.txt):"
for c in "${!per_class[@]}"; do printf '%6d  %s\n' "${per_class[$c]}" "$c"; done | sort -rn
echo "every program judged: target/model-matrices/records.txt (programs under target/model-matrices/emit/)"
excl_failed=0
excl_report || excl_failed=${#excl_fail[@]}
if ((${#unlisted[@]})); then
    echo "NEW: disagreements model/matrix-disagreements.txt does not list (${#unlisted[@]}):"
    printf '  %s\n' "${unlisted[@]}" | LC_ALL=C sort
fi
if ((${#stale[@]})); then
    echo "STALE: listed disagreements that no longer occur; delete their rows (${#stale[@]}):"
    printf '  %s\n' "${stale[@]}" | LC_ALL=C sort
fi
if ((${#unclassified[@]})); then
    echo "UNCLASSIFIED: rows of class \`unclassified\` (${#unclassified[@]}); class each by hand"
fi
if ((inside == 0)); then
    echo "model-matrices-diff: no matrix program inside the fragment; is $weir the checker?" >&2
    exit 1
fi
if ((${#unlisted[@]} + ${#stale[@]} + ${#unclassified[@]} + excl_failed)); then
    echo "model-matrices-diff: FAILED (${#unlisted[@]} new, ${#stale[@]} stale, ${#unclassified[@]} unclassified, $excl_failed failing a gating reading of ExclInv)"
    exit 1
fi
echo "model-matrices-diff: ok"
