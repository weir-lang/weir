#!/bin/bash
# The scaling experiments of docs/research/check-scaling.md: one line per (dimension, size,
# lines, instructions of `weir check --lib`). Usage: sweep.sh <weir> [cpus]; ONLY=<regex> picks
# dimensions. Programs are written to $TMPDIR/check-scaling.
W=$(realpath "$1"); CPUS=${2:-12,28}; B=$(dirname "$(realpath "$0")")
D=${TMPDIR:?set TMPDIR on disk}/check-scaling; mkdir -p "$D"; cd "$D" || exit 1
m() { [[ -n "$ONLY" && ! "$1" =~ $ONLY ]] && return # name size K V F S stmt pub
  local f="$1-$2.weir"
  python3 "$B/gen.py" "$3" "$4" "$5" "$6" "$7" "$8" > "$f"
  local n; n=$(perf stat -x, -e instructions:u taskset -c "$CPUS" "$W" check --lib "$f" 2>&1 >/dev/null | grep instructions | cut -d, -f1)
  printf '%s\t%s\t%s\t%s\n' "$1" "$2" "$(wc -l < "$f")" "$n"
}
for k in 2 4 8 16; do m types $k $k 8 10 10 plain 0; done
for v in 4 8 16 32; do m variants $v 4 $v 10 10 plain 0; done
for s in 20 40 80 160; do m stmts $s 4 8 2 $s plain 0; done
for s in 20 40 80 160; do m stmts-small $s 1 4 2 $s plain 0; done
for s in 20 40 80 160; do m qexits $s 4 8 2 $s q 0; done
for s in 20 40 80 160; do m qexits-small $s 1 4 2 $s q 0; done
for s in 20 40 80 160; do m q0-small $s 1 4 2 $s q0 0; done
for s in 20 40 80 160; do m lets-small $s 1 4 2 $s lets 0; done
for s in 10 20 40 80; do m nest $s 4 8 2 $s nest 0; done
for s in 20 40 80 160; do m arms $s 4 8 2 $s arm 0; done
for f in 10 20 40 80; do m functions $f 4 8 $f 10 plain 0; done
for f in 10 20 40 80; do m pubfns $f 4 8 $f 10 plain 1; done
for s in 2 4 8 16; do m loopnest $s 4 8 2 $s loopnest 0; done
for s in 20 40 80 160; do m loop $s 4 8 2 $s loop 0; done
