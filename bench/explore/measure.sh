#!/usr/bin/env bash
# The interpreter's speed rows (round r12172): instructions, cycles and peak RSS of each command
# below, run once by the given `weir` (build it with `cargo build --profile measure`), pinned to
# one cpu. Instructions do not move with the host's load; cycles and RSS do a little. Fails on a
# cell it could not read.
#   bash bench/explore/measure.sh <weir> [row...]   (rows: loop echo echo-nockpt run check
#   buf_sort raft; default all but raft, whose run is about 100 s and 1.5 GiB)
#   CPU=n (default 12): the cpu the commands run on. Run from the repository root.
set -euo pipefail
weir=$(realpath "$1")
shift
cpu=${CPU:-12}
rows=("$@")
[ ${#rows[@]} -gt 0 ] || rows=(loop echo echo-nockpt run check buf_sort)
here=$(dirname "$0")

cmd_of() {
    case $1 in
    loop) echo "run $here/loop.weir" ;;
    echo) echo "explore --jobs 1 --max-paths 8000 $here/main.weir" ;;
    echo-nockpt) echo "explore --jobs 1 --max-paths 8000 --checkpoint-memory 0 $here/main.weir" ;;
    run) echo "run $here/main.weir" ;;
    check) echo "check $here/main.weir" ;;
    buf_sort) echo "test tests/std/buf_sort.weir" ;;
    raft) echo "explore --jobs 1 --stop-on-failure --max-fuel 50000000 --max-paths 200 examples/raft/hunt.weir -- figure8 3 4 0" ;;
    *) echo "unknown row $1" >&2; exit 2 ;;
    esac
}

# The command's `perf stat` lines, then its process tree's peak RSS in KiB (`rss=<n>`).
measure() {
    python3 - "$@" <<'EOF'
import resource, subprocess, sys
r = subprocess.run(sys.argv[1:], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
sys.stdout.write(r.stderr)
print("rss=%d" % resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
EOF
}

printf '| row | command | instructions | cycles | peak RSS (MiB) |\n|---|---|---|---|---|\n'
for row in "${rows[@]}"; do
    cmd=$(cmd_of "$row")
    # shellcheck disable=SC2086
    out=$(measure taskset -c "$cpu" perf stat -x, -e instructions:u,cycles:u "$weir" $cmd)
    ins=$(awk -F, '$3 ~ /^instructions/ { print $1 }' <<<"$out")
    cyc=$(awk -F, '$3 ~ /^cycles/ { print $1 }' <<<"$out")
    rss=$(sed -n 's/^rss=//p' <<<"$out")
    for cell in "$ins" "$cyc" "$rss"; do
        if ! [[ $cell =~ ^[0-9]+$ ]]; then
            echo "measure.sh: row $row: unread cell '$cell' in:" >&2
            echo "$out" >&2
            exit 1
        fi
    done
    printf '| %s | `weir %s` | %s | %s | %d |\n' "$row" "$cmd" "$ins" "$cyc" $((rss / 1024))
done
