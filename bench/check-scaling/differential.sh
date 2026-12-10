#!/bin/bash
# The verdict differential of docs/research/check-scaling.md: `weir check --format json` byte
# for byte, and its exit code, between two binaries over tests/std, examples and selfhost (each
# selfhost file also `--lib`). Usage: differential.sh <old weir> <new weir> [cpus]; prints each
# file that differs and a count; exit 1 if any does.
OLD=$(realpath "$1"); NEW=$(realpath "$2"); CPUS=${3:-12,28}
cd "$(dirname "$(realpath "$0")")/../.." || exit 1
D=${TMPDIR:?set TMPDIR on disk}/check-differential; mkdir -p "$D"
n=0; bad=0
one() {
  local a b ea eb
  a=$(taskset -c "$CPUS" "$OLD" check --format json "$@" 2>&1); ea=$?
  b=$(taskset -c "$CPUS" "$NEW" check --format json "$@" 2>&1); eb=$?
  n=$((n + 1))
  if [[ "$a" != "$b" || $ea != "$eb" ]]; then
    bad=$((bad + 1)); echo "DIFF ($ea/$eb): $*"
    printf '%s\n' "$a" > "$D/old-$bad"; printf '%s\n' "$b" > "$D/new-$bad"
  fi
}
while IFS= read -r f; do one "$f"; done < <(find tests/std examples selfhost -name '*.weir' | sort)
for f in selfhost/*.weir; do one --lib "$f"; done
echo "$n checks, $bad differ"
[[ $bad == 0 ]]
