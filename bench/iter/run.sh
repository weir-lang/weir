#!/usr/bin/env bash
# L3's iterator bench (results.md): the sum of a mapped, filtered range through std::iter's chain
# (chain.weir), the same computation as a Weir hand loop (hand.weir), pushed through three handler
# stages (yield.weir's `tail` op, yield_linear.weir's `linear` op whose clauses run in place,
# yield_held.weir's whose sink holds the producer's continuation, yield_deep.weir's the same with
# the producer two calls deeper, yield_task.weir's linear pipeline in a `std::task::Pool` task),
# and Rust's iterator chain (rust/src/bin/chain.rs); and task_park.weir, a `std::task::Pool` task
# parking in a loop, which prints its own outcome. Builds the Weir programs with `weir build -O`
# and the Rust twin as bench/kernels' are (LLVM -O2, one unit, no LTO), checks the others print
# the same outcome, then reports hyperfine medians over 15 runs: wall time, user-space
# instructions and cycles. Run from the repository root after `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir for binaries (default target/iter-bench)
#   QUIET=load (default 4): measure only once the one-minute load average is at most this (waiting
#   at most ten minutes; standing rule 32), else exit 3 with the measurement owed. CHECK=1 builds,
#   compares the outcomes and runs each binary once, measuring nothing.
set -euo pipefail

WEIR=${WEIR:-target/release/weir}
OUT=${OUT:-target/iter-bench}
QUIET=${QUIET:-4}
mkdir -p "$OUT"

(cd bench/iter/rust && RUSTC_WRAPPER='' CARGO_PROFILE_RELEASE_LTO=false \
    CARGO_PROFILE_RELEASE_INCREMENTAL=false cargo build --release -q)
"$WEIR" build -O -o "$OUT/chain" bench/iter/chain.weir
"$WEIR" build -O -o "$OUT/hand" bench/iter/hand.weir
"$WEIR" build -O -o "$OUT/yield" bench/iter/yield.weir
"$WEIR" build -O -o "$OUT/yield_linear" bench/iter/yield_linear.weir
"$WEIR" build -O -o "$OUT/yield_held" bench/iter/yield_held.weir
"$WEIR" build -O -o "$OUT/yield_deep" bench/iter/yield_deep.weir
"$WEIR" build -O -o "$OUT/yield_task" bench/iter/yield_task.weir
"$WEIR" build -O -o "$OUT/task_park" bench/iter/task_park.weir
# `--report` prints the outcome line the Rust twin prints (decision 4210); a binary reads its
# runtime flags from `WEIR_RT` (decision 4503), which the Rust twin ignores.
export WEIR_RT=--report
BINS=("$OUT/chain" "$OUT/hand" "$OUT/yield" "$OUT/yield_linear" "$OUT/yield_held"
    "$OUT/yield_deep" "$OUT/yield_task" bench/iter/rust/target/release/chain)
OWN=("$OUT/task_park")
want=$(${BINS[0]} | head -n 1)
for b in "${BINS[@]:1}"; do
    got=$($b | head -n 1)
    if [ "$got" != "$want" ]; then
        echo "$b printed '$got', ${BINS[0]} printed '$want'" >&2
        exit 1
    fi
done
if [ "${CHECK:-0}" = 1 ]; then
    TIMEFORMAT="%R s"
    for b in "${BINS[@]}" "${OWN[@]}"; do
        echo -n "$b: "
        { time $b >/dev/null; } 2>&1
    done
    exit 0
fi

for _ in $(seq 60); do
    load=$(cut -d' ' -f1 /proc/loadavg)
    if python3 -c "import sys; sys.exit(0 if $load <= $QUIET else 1)"; then
        break
    fi
    sleep 10
done
if ! python3 -c "import sys; sys.exit(0 if $load <= $QUIET else 1)"; then
    echo "load average $load above $QUIET: measurement owed" >&2
    exit 3
fi

# Medians over 15 runs after 3 warmups: wall ms, user-space instructions and cycles in millions.
measure() {
    local j
    j=$(mktemp)
    hyperfine -N --style none --warmup 3 --runs 15 --export-json "$j" "$1" >/dev/null 2>&1
    python3 - "$j" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))["results"][0]["summary"]
print("%.1f %.0f %.0f" % (s["time_wall_clock"]["median"] * 1000,
                          s["instructions"]["median"] / 1e6, s["cpu_cycles"]["median"] / 1e6))
PY
    rm -f "$j"
}

uptime
echo "| program | ms | Minstr | Mcyc |"
echo "|---|---|---|---|"
for b in "${BINS[@]}" "${OWN[@]}"; do
    read -r t i c <<<"$(measure "$b")"
    echo "| $b | $t | $i | $c |"
done
uptime
