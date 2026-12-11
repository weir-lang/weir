#!/usr/bin/env bash
# The scale measurements of docs/research/flagship.md, taken the same way at each size:
#   bench/raft/measure.sh [label]     (from the repository root; WEIR defaults to the release build)
# Prints lines per module, then for each main: `weir check` wall time, instructions and peak RSS,
# `weir build -O` wall time, binary size and native instance count, and `weir explore` paths per
# second and peak RSS on the search harness.
set -u
WEIR=${WEIR:-$PWD/target/release/weir}
OUT=${TMPDIR:-/tmp}/raft-measure
mkdir -p "$OUT"
label=${1:-now}
rss() { python3 -c '
import resource, subprocess, sys, time
t = time.time(); r = subprocess.run(sys.argv[1:], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"{time.time() - t:.2f}s {ru.ru_maxrss // 1024}MiB exit={r.returncode}")
' "$@"; }
echo "## $label"
echo "### lines"
wc -l examples/raft/*.weir | sort -n
for m in search threads io_uring; do
  f=examples/raft/$m.weir
  echo "### $m"
  echo "check wall/rss: $(rss "$WEIR" check "$f")"
  perf stat -x, -e instructions:u "$WEIR" check "$f" 2>&1 >/dev/null | bench/perf_counted.sh instructions:u | awk '{printf "check instructions:u %.3e\n", $1}'
  if [ "$m" != search ] || [ "${BUILD_SEARCH:-0}" = 1 ]; then
    echo "build -O wall/rss: $(rss "$WEIR" build -O "$f" -o "$OUT/$m")"
    [ -f "$OUT/$m" ] && echo "binary bytes: $(stat -c %s "$OUT/$m")"
    "$WEIR" build -O --instances "$f" -o "$OUT/$m.i" 2>&1 | awk '/^instances:/ {n += $NF; k++} END {printf "native instances: %d over %d items\n", n, k}'
  fi
done
if [ -n "${EXPLORE_PATHS:-}" ]; then
  echo "### explore"
  echo "explore --max-paths $EXPLORE_PATHS wall/rss: $(rss "$WEIR" explore --max-paths "$EXPLORE_PATHS" --max-fuel 100000000 examples/raft/search.weir)"
fi
