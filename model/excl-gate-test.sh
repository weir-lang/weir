#!/usr/bin/env bash
# The at-use check of `ExclInv` that `just model-diff` and `just model-matrices-diff` gate on
# (model/judge.sh `excl_tally`, `excl_report`; `kw --excl-inv`, model/KW/ExclRun.lean), planted:
# no accepted program fails a gating reading (the checker rejects them all), so the test makes one
# fail through `kw`'s test switch `KW_EXCL_PLANT=<reading>`, which fails that reading at step 0.
# On the accepted corpus case A-loan-reborrow-read-before-call-block.w, a planted gating reading
# (`use-excl`) fails the gate naming the program, the reading and the step; a planted reading that
# does not gate (`use-rel`, decision 8490) and no plant do not; on a rejected case a planted gating
# reading is tallied, never a failure; a name that is no reading fails `kw` (a FAIL record). Needs
# the release `weir` and the `kw` the recipes build; seconds; `just model-diff` runs it after
# model/diff.sh.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
export weir="${CARGO_TARGET_DIR:-$root/target}/release/weir"
export kw="$root/model/.lake/build/bin/kw" excl_inv=1
jobs=1
# shellcheck source=model/judge.sh
source "$root/model/judge.sh"
fail() { echo "excl-gate-test: $*" >&2; exit 1; }
acc=$root/tests/corpus/accept/A-loan-reborrow-read-before-call-block.w
rej=$root/tests/corpus/reject/R-loan-param-mut-reborrow-write.w

# judge <file> [plant]: the IN record's kw verdict, `excl` and `excl-gate` fields.
judge() {
    local r
    r=$(KW_EXCL_PLANT=${2:-} judge_one "$1")
    [[ $r == IN$'\037'* ]] || { echo "$r"; return; }
    IFS=$'\037' read -r _ _ _ got_ok _ _ _ _ _ _ _ _ excl gate <<<"$r"
    echo "$got_ok|$excl|$gate"
}
# gate <name> <record from judge>: excl_tally then excl_report, its output and status (run in a
# subshell, so each starts from no tally).
gate() {
    local ok excl g
    IFS='|' read -r ok excl g <<<"$2"
    excl_tally "$1" "$ok" "$excl" "$g"
    excl_report
}

r=$(judge "$acc")
[[ $r == accepts\|*\|use-shared\ ok\ use-excl\ ok ]] || fail "unplanted accepted record: $r"
out=$(gate A "$r") || fail "unplanted accepted program failed the gate: $out"

r=$(judge "$acc" use-excl)
[[ $r == accepts\|*use-excl\ 0@*\|*use-excl\ 0@* ]] || fail "planted use-excl record: $r"
if out=$(gate A-loan-reborrow-read-before-call-block.w "$r"); then fail "planted use-excl passed the gate: $out"; fi
grep -qx '  A-loan-reborrow-read-before-call-block.w: use-excl 0@[0-9]*' <<<"$out" || fail "planted use-excl not named: $out"
grep -q '^excl at use: 1 accepted programs, 1 failing' <<<"$out" || fail "planted use-excl summary: $out"

r=$(judge "$acc" use-rel)
[[ $r == accepts\|*use-rel\ 0@*\|use-shared\ ok\ use-excl\ ok ]] || fail "planted use-rel record: $r"
out=$(gate A "$r") || fail "planted use-rel, which does not gate, failed the gate: $out"

r=$(judge "$rej" use-excl)
[[ $r == rejects\|*use-excl\ 0@* ]] || fail "planted rejected record: $r"
out=$(gate R "$r") || fail "a rejected program failed the gate: $out"

r=$(KW_EXCL_PLANT=no-such-reading judge_one "$acc")
[[ $r == FAIL$'\037'*no-such-reading* ]] || fail "unknown plant: $r"
echo "excl-gate-test: ok"
