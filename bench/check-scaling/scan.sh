#!/bin/bash
# `weir check` instructions:u of every program of tests/std, examples and selfhost, one run each,
# the base and the new binary on the same cpu (backlog L38 item 30; round r11011's ten rows missed
# a +55% regression on one tests/std program). Prints each program more than <pct> (default 2)
# percent slower and the totals; the per-program numbers go to $TMPDIR/check-scan.out.
# Usage: scan.sh <base weir> <new weir> <cpu,cpu,...> [pct], from anywhere.
set -u
B=$(realpath "$1"); N=$(realpath "$2"); CPUS=$3; PCT=${4:-2}
cd "$(dirname "$(realpath "$0")")/../.." || exit 1
OUT=${TMPDIR:?set TMPDIR on disk}/check-scan.out
one() {
  local f=$1 k c d b x y
  k=$(echo "$CPUS" | tr ',' '\n' | wc -l)
  c=$(echo "$CPUS" | cut -d, -f$(($(echo "$f" | cksum | cut -d' ' -f1) % k + 1)))
  d=$(dirname "$f"); b=$(basename "$f")
  x=$(cd "$d" && taskset -c "$c" perf stat -x, -e instructions:u "$B" check --format short "$b" 2>&1 >/dev/null | awk -F, '/instructions/{print $1}')
  y=$(cd "$d" && taskset -c "$c" perf stat -x, -e instructions:u "$N" check --format short "$b" 2>&1 >/dev/null | awk -F, '/instructions/{print $1}')
  echo "$f $x $y"
}
export -f one; export B N CPUS
{ ls tests/std/*.weir; find examples selfhost -name '*.weir' | sort; } |
  xargs -P "$(echo "$CPUS" | tr ',' '\n' | wc -l)" -I{} bash -c 'one {}' > "$OUT"
awk -v pct="$PCT" '{r = $3 / $2; if (r > 1 + pct / 100) printf "WORSE %s %.0fM -> %.0fM %+.1f%%\n", $1, $2 / 1e6, $3 / 1e6, (r - 1) * 100; tb += $2; tn += $3}
  END {printf "%d programs, total %.0fM -> %.0fM %+.2f%%\n", NR, tb / 1e6, tn / 1e6, (tn / tb - 1) * 100}' "$OUT"
