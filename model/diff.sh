#!/usr/bin/env bash
# Differential test of the kernel model (`kw`) against `weir` over the corpus and surface-suite
# (tests/surface/{accept,reject}/*.weir, decision 9885) programs inside the Kernel W fragment;
# surface cases are named `surface/<dir>/<file>`. `KW.check` transcribes `weir check` there, so
# any disagreement fails the run:
# a verdict, a (rule, line) set, a run or unchecked-run category, a `kw` failure or a crashed
# `weir`. So does a stuck state reached by a program the model's own checker or the proved checker
# check₂ on some proof level accepts (a model bug, or a contradiction of that level's soundness
# theorem, or of the claim `WRSound`), a region release or backing run on an explored path of a
# program weir and `KW.check` accept that `KW.check`'s walk never visits (`walk: unvisited`,
# research/s6-kernel-regions.md §2.4; tallied as `walk:`), a case `KW.check` accepts on whose
# default path a gating reading of the machine invariant `ExclInv` fails (`kw --excl-inv`,
# `KW.ExclRun.Reading.gates`; model/judge.sh `excl_report`, which tallies every reading), and a
# case of model/inside.txt, the pinned fragment, now outside it (`MODEL_DIFF_PIN=1` rewrites the
# pin; cases entering are listed, not failures). check₂ is not a transcription: its verdicts are
# tallied against weir's per level in named classes (core.md §9 "Proofs"): stricter than weir, and
# accepting a program weir rejects for a rule no monitor of the level observes; these are
# reported, not failures. Judging is model/judge.sh's, shared with model/gen-diff.sh and
# model/matrices-diff.sh; `MODEL_DIFF_JOBS=<j>` (default nproc).
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
export PATH="$HOME/.elan/bin:$PATH"
jobs=${MODEL_DIFF_JOBS:-$(nproc)}
# shellcheck source=model/judge.sh
source "$root/model/judge.sh"

# The `#guard` test modules fail the build when a pinned verdict or run changes. `kw` imports only
# the checkers and the semantics (`KW.W4`, `KW.WR` and below), not the proofs: `just model` builds
# `KW.Soundness`, whose `#guard_msgs` fail when a proof depends on `sorry` or a new axiom.
(cd "$root/model" && lake build kw KW.SemanticsTest KW.CheckTest)
(cd "$root" && RUSTC_WRAPPER= cargo build --release --quiet)

export weir="${CARGO_TARGET_DIR:-$root/target}/release/weir"
[[ -x $weir ]] || { echo "model-diff: no weir binary at $weir" >&2; exit 1; }
export kw="$root/model/.lake/build/bin/kw" excl_inv=1

inside_accept=0 inside_reject=0 outside=0 parse=0
exact=0 verdict=0 run_cmp=0 run_ok=0 walk_cmp=0 walk_ok=0
declare -A reasons=()
failures=()
inside_cases=()
disagreements=()
bugs=()
# Monitors weir has and Kernel W's semantics has no stuck state for (`KW.Monitor`), named here so
# the gap is counted on every run: an in-fragment reject case whose `UNCHECKED` line names one is
# compared on the checker's verdict and (rule, line) set only, and listed below. The list grows
# only by a decision; a mirror in `KW/Semantics.lean` removes its monitor (core.md §9). Kernel W
# mirrors `noalias` (decision 7970's entry, core.md §8.24; round r8100's KWTag); `region-identity`
# (core.md §8.25) joined by decision 12709, `KW.Monitor` having no such stuck state.
unmodelled=(region-identity)
verdict_only=()

# `//~ KEY value` lines of a case, value only.
ann() { sed -n "s|^[[:space:]]*//~ $1[[:space:]]*||p" "$2"; }

records=$(printf '%s\0' "$root"/tests/corpus/accept/*.w "$root"/tests/corpus/reject/*.w \
    "$root"/tests/surface/accept/*.weir "$root"/tests/surface/reject/*.weir | judge_files)
while IFS=$'\037' read -r kind f want_ok got_ok same proofs got_run at want got _ walk excl excl_gate; do
    case_name=${f#"$root/tests/corpus/"}
    case_name=${case_name#"$root/tests/"}
    accept=false
    [[ $case_name == accept/* || $case_name == surface/accept/* ]] && accept=true
    case $kind in
        PARSE)
            parse=$((parse + 1))
            continue
            ;;
        OUT)
            outside=$((outside + 1))
            reasons[$want_ok]=$((${reasons[$want_ok]:-0} + 1))
            continue
            ;;
        FAIL)
            failures+=("$case_name: $want_ok")
            continue
            ;;
    esac
    if $accept; then inside_accept=$((inside_accept + 1)); else inside_reject=$((inside_reject + 1)); fi
    inside_cases+=("$case_name")

    # (a) verdict and (rule, line) set.
    if [[ $want_ok == "$got_ok" ]]; then
        verdict=$((verdict + 1))
    else
        disagreements+=("$case_name: verdict: weir $want_ok, kw $got_ok")
    fi
    if [[ $same == 1 ]]; then
        exact=$((exact + 1))
    elif [[ $want_ok == "$got_ok" ]]; then
        disagreements+=("$case_name: diagnostics: weir $want, kw $got")
    fi

    if accepted_stuck "$got_ok" "$proofs" "$got_run"; then
        bugs+=("$case_name: kw $got_ok, check₂ $proofs, run $got_run $at")
    fi
    if [[ $want_ok == accepts && $got_ok == accepts ]]; then
        walk_cmp=$((walk_cmp + 1))
        [[ $walk == ok ]] && walk_ok=$((walk_ok + 1))
    fi
    if walk_unvisited "$want_ok" "$got_ok" "$walk"; then
        bugs+=("$case_name: walk: $walk")
    fi
    tally_proofs "$case_name" "$want_ok" "$want" "$proofs"
    excl_tally "$case_name" "$got_ok" "$excl" "$excl_gate"
    if $accept; then
        # (b) the default path's outcome: the annotation, else what `weir run` gives.
        want_run=$(ann OUTCOME "$f")
        if [[ -n $want_run ]]; then
            want_run="outcome $want_run"
        else
            want_run=$("$weir" run "$f" 2>/dev/null | sed -n '1s/^outcome: /outcome /p' || true)
        fi
        run_cmp=$((run_cmp + 1))
        if [[ $got_run == "$want_run" ]]; then
            run_ok=$((run_ok + 1))
        else
            disagreements+=("$case_name: run: weir $want_run, kw $got_run")
        fi
    else
        # (c) the unchecked run's category; the model does not say which limit ran out.
        want_run=$(ann UNCHECKED "$f")
        if [[ -n $want_run ]]; then
            want_run=${want_run%% fuel}
            want_run=${want_run%% depth}
            if [[ " ${unmodelled[*]} " == *" ${want_run#violation } "* ]]; then
                verdict_only+=("$case_name: weir $want_run, kw $got_run")
                continue
            fi
            run_cmp=$((run_cmp + 1))
            got_cat=$got_run
            [[ $got_cat == outcome* ]] && got_cat=outcome
            if [[ $got_cat == "$want_run" ]]; then
                run_ok=$((run_ok + 1))
            else
                disagreements+=("$case_name: unchecked run: weir $want_run, kw $got_run")
            fi
        fi
    fi
done <<<"$records"

inside=$((inside_accept + inside_reject))
echo "inside the fragment: $inside ($inside_accept accept, $inside_reject reject); outside: $outside; parse errors: $parse"
echo "top reasons outside:"
# `awk` reads to the end: `head` closing early is a SIGPIPE to `sort`, exit 141 under pipefail.
for r in "${!reasons[@]}"; do printf '%6d  %s\n' "${reasons[$r]}" "$r"; done | sort -rn | awk 'NR <= 15'
echo "exact (rule, line) agreement: $exact/$inside"
echo "verdict agreement: $verdict/$inside"
echo "run agreement: $run_ok/$run_cmp"
echo "monitors the model does not have: ${unmodelled[*]}; ${#verdict_only[@]} in-fragment cases compared on verdict only:"
((${#verdict_only[@]} == 0)) || printf '  %s\n' "${verdict_only[@]}"
echo "walk: $walk_ok/$walk_cmp weir- and kw-accepted cases visit every release and backing run"
print_proofs
excl_failed=0
excl_report || excl_failed=1
if ((${#failures[@]})); then
    echo "FAILURES: a crashed weir or kw (${#failures[@]}):"
    printf '  %s\n' "${failures[@]}"
fi
if ((${#disagreements[@]})); then
    echo "DISAGREEMENTS: KW.check and weir differ (${#disagreements[@]}):"
    printf '  %s\n' "${disagreements[@]}"
fi
if ((${#bugs[@]})); then
    echo "MODEL BUGS: kw- or check₂-accepted programs reaching a stuck state, or walks missing a release or backing run (${#bugs[@]}):"
    printf '  %s\n' "${bugs[@]}"
fi
# The pinned fragment: a case leaving it fails the run; one entering it is listed for the re-pin.
pin="$root/model/inside.txt"
now=$(printf '%s\n' "${inside_cases[@]}" | LC_ALL=C sort)
[[ -n ${MODEL_DIFF_PIN:-} ]] && echo "$now" >"$pin"
mapfile -t left < <(LC_ALL=C comm -23 "$pin" - <<<"$now")
mapfile -t entered < <(LC_ALL=C comm -13 "$pin" - <<<"$now")
if ((${#entered[@]})); then
    echo "entered the fragment, not in model/inside.txt (${#entered[@]}); MODEL_DIFF_PIN=1 just model-diff re-pins:"
    printf '  %s\n' "${entered[@]}"
fi
if ((${#left[@]})); then
    echo "LEFT THE FRAGMENT: cases of model/inside.txt now outside it or gone (${#left[@]}); MODEL_DIFF_PIN=1 just model-diff re-pins:"
    printf '  %s\n' "${left[@]}"
fi
((${#failures[@]} + ${#disagreements[@]} + ${#bugs[@]} + ${#left[@]} + excl_failed == 0))
