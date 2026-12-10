#!/bin/bash
# verdict-diff.sh <base weir> <new weir> <out>: the whole repository's verdict differential (round
# r7100's spikes/r7100-loan/entry-merge/diff.sh, which now forwards here). `weir check --format json`
# exit code and output (every diagnostic's rule, span, message, notes and fixes, in the one form
# every binary prints alike whatever its default text layout), base against new, over:
# tests/corpus, tests/surface, tests/std, tests/rust-oracle
# (where decision 11255's internal error sat unseen), std/ by `check --lib`,
# examples/, spikes/r7100-loan/audit/, spikes/r7100-entry/*.w, the witnesses round r7100 kept
# (spikes/r7100-entry/{exit,child}/findings, spikes/r7100-{entry,loan}/mutate-findings), every route
# matrix of tests/matrices/list.txt (`scripts/matrices.py emit`, written under <out>.gen/<name>/),
# and the program files no list above holds (tests/cli, tests/native, tests/taste, tests/readme,
# tests/examples-extra, tests/fmt, tests/por, bench/, playground/landing), where decision 7319's
# refusal sat unseen (tests/native.rs's embedded programs: spikes/r7100-loan/loop-escape/embedded.py).
# The monitors' verdict on the matrices is `just matrices-diff`'s; this one compares outputs.
# Writes <out>: a DIFF block per program whose exit or output differs, and <out>.verdicts:
# `<file> <base exit> <new exit>` per program. Run from the repository root; JOBS workers (default:
# the cpus this shell may run on), under `taskset -c $CORES` when CORES is set.
set -u
B=$(realpath "$1"); N=$(realpath "$2"); OUT=$(realpath -m "$3")
ROOT=$(pwd)
D=$(mktemp -d); G=$OUT.gen
rm -rf "$G"; mkdir -p "$G"
WEIR="$N" python3 scripts/matrices.py emit "$G" || exit 1
{ find tests/corpus spikes/r7100-loan/audit -name '*.w'; find tests/surface tests/std tests/rust-oracle -name '*.weir';
  ls std/*.weir; find examples -name '*.w' -o -name '*.weir'; ls spikes/r7100-entry/*.w
  find spikes/r7100-entry/exit/findings spikes/r7100-entry/child/findings \
    spikes/r7100-entry/mutate-findings spikes/r7100-loan/mutate-findings -name '*.w'
  find tests/cli tests/native tests/taste tests/readme tests/examples-extra tests/fmt tests/por \
    bench playground/landing -name '*.w' -o -name '*.weir'
  find "$G" -name '*.w' -o -name '*.weir'; } | sort -u > "$OUT.files"
one() {
  f=$1; key=${f//\//__}
  if [[ $f == std/* ]]; then
    a=$(cd "$ROOT" && timeout 300 "$B" check --lib --format json "$f" 2>&1; echo "exit=$?")
    b=$(cd "$ROOT" && timeout 300 "$N" check --lib --format json "$f" 2>&1; echo "exit=$?")
  else
    dir=$(dirname "$f"); [[ $dir == /* ]] || dir=$ROOT/$dir
    a=$(cd "$dir" && timeout 300 "$B" check --format json "$(basename "$f")" 2>&1; echo "exit=$?")
    b=$(cd "$dir" && timeout 300 "$N" check --format json "$(basename "$f")" 2>&1; echo "exit=$?")
  fi
  printf '%s %s %s\n' "$f" "${a##*exit=}" "${b##*exit=}" > "$D/$key.v"
  if [ "$a" != "$b" ]; then printf 'DIFF %s\n--- base\n%s\n--- new\n%s\n' "$f" "$a" "$b" > "$D/$key.d"; fi
  return 0
}
export -f one; export B N ROOT D
pin=(); [ -z "${CORES:-}" ] || pin=(taskset -c "$CORES")
"${pin[@]}" xargs -P "${JOBS:-$(nproc)}" -I{} bash -c 'one "$1"' _ {} < "$OUT.files"
find "$D" -name '*.v' -exec cat {} + | sort > "$OUT.verdicts"
find "$D" -name '*.d' -exec cat {} + > "$OUT"
rm -rf "$D"
echo "programs: $(wc -l < "$OUT.files"), differing: $(grep -c '^DIFF ' "$OUT")"
