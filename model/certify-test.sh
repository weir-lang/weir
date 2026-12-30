#!/usr/bin/env bash
# The test of `just certify` (model/certify.sh, docs/research/certify.md) over five corpus cases
# `weir check` accepts: three that check₂ certifies (one in W₄ with a struct with fields, F1; one in
# W₃ whose `finally` hands its capability to a function that never pauses through it), one outside
# every proved fragment (drop glue on a struct with fields), one inside W₃ that check₂ refuses
# (W3.ContSyn's exclusion, the completeness gap); each pinned to its line and exit.
# Seconds once the release `weir` and `kw` are built; `just model-diff` runs it after
# model/excl-gate-test.sh.
# With no Lean toolchain it fails, unless `WEIR_ALLOW_NO_LEAN=1`, which skips it with a note on
# stderr (docs/process.md §8 item 5).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
if ! PATH="$HOME/.elan/bin:$PATH" command -v lake >/dev/null; then
    if [[ ${WEIR_ALLOW_NO_LEAN:-} == 1 ]]; then
        echo "certify-test: skipped, no Lean toolchain (WEIR_ALLOW_NO_LEAN=1)" >&2
        exit 0
    fi
    echo "certify-test: no Lean toolchain (lake) on PATH or in ~/.elan/bin; install elan, or set WEIR_ALLOW_NO_LEAN=1 to skip" >&2
    exit 1
fi
fail() { echo "certify-test: $*" >&2; exit 1; }
# expect <case> <exit> <line>
expect() {
    local out rc=0
    out=$("$root/model/certify.sh" "$root/tests/corpus/$1") || rc=$?
    [[ $rc == "$2" && $out == "$3" ]] || fail "$1: exit $rc, '$out'; want exit $2, '$3'"
}
expect accept/A-clause-abort-ends-at-with.w 0 'certified: W₂ (w2_sound)'
expect accept/A-abort-guarded.w 0 'certified: W₄ (w4_sound)'
expect accept/A-pause-finally-hands-on-what-only-reads.w 0 'certified: W₃ (w3_sound)'
expect accept/A-field-drop.w 1 'not certified: outside W₂, W₃ and W₄ (inside WR, whose soundness is not proved): struct File'
expect accept/A-cont-moved-then-halts.w 1 'not certified: in W₃, check₂ rejects handler P at a `with` site'"'"'s signatures'
echo "certify-test: ok"
