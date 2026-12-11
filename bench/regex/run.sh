#!/usr/bin/env bash
# Runs bench/regex: std::regex against the regex crate on rebar's workloads (README.md). Fetches
# and checks the inputs, builds regex.weir and its Rust twin at the x86-64 baseline and for the
# host CPU, checks that each benchmark prints rebar's count on both sides, then measures user
# instructions per haystack byte (per compile for the compile model) with perf stat, pinned to one
# cpu, and wall time with hyperfine only when the host is quiet. Prints markdown; exits 1 when a
# count disagrees. Run from anywhere after `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir); WEIR_COMMIT=the commit it was built from
#     (default: this checkout's HEAD when WEIR is unset)
#   OUT=dir for binaries and prepared inputs (default target/regex)
#   CPUS="baseline native" (default both): `weir build -O` and an empty RUSTFLAGS; then
#     `--target-cpu native` and `RUSTFLAGS=-C target-cpu=native`
#   ONLY="name …" to run some of benchmarks.tsv's rows; RUNS=3 perf runs per (side, rounds)
#   PIN=cpu the measured programs run on (default the lowest cpu this script may use)
#   LOAD_MAX=4: at or above this one-minute load, wall time is not measured
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
if [ -n "${WEIR:-}" ]; then
    WEIR_COMMIT=${WEIR_COMMIT:-unknown (set WEIR_COMMIT)}
else
    WEIR=$ROOT/target/release/weir
    WEIR_COMMIT=${WEIR_COMMIT:-$(git -C "$ROOT" rev-parse --short HEAD)}
fi
WEIR=$(realpath "$WEIR")
OUT=$(realpath -m "${OUT:-$ROOT/target/regex}")
CPUS=${CPUS:-baseline native}
RUNS=${RUNS:-3}
LOAD_MAX=${LOAD_MAX:-4}
PIN=${PIN:-$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')}
REV=$(sed -n 's/^REV=//p' "$HERE/fetch.sh")
for tool in perf hyperfine taskset python3 cargo clang; do
    command -v "$tool" >/dev/null || {
        echo "run.sh: required tool not found: $tool" >&2
        exit 2
    }
done

"$HERE/fetch.sh"
cd "$HERE"
PREP=$OUT/prep
mkdir -p "$PREP"

# Each row's pattern and haystack as the bytes both programs read: rebar's flags written before
# the pattern, a pattern file trimmed, a haystack cut to its lines as rebar cuts it. Prints
# `name model rounds count bytes` per row.
rows=$(python3 - "$PREP" "${ONLY:-}" <<'EOF'
import os, sys
prep, only = sys.argv[1], sys.argv[2].split()
for line in open("benchmarks.tsv", encoding="utf-8"):
    if line.startswith("#") or not line.strip():
        continue
    name, _src, model, flags, pat, hay, rounds, count = line.rstrip("\n").split("\t")
    if only and name not in only:
        continue
    if pat.startswith("@"):
        pat = open("data/regexes/" + pat[1:], encoding="utf-8").read().strip()
    if flags != ".":
        pat = "(?" + flags + ")" + pat
    if hay.startswith("="):
        h = hay[1:].encode()
    else:
        path, _, span = hay.partition(":")
        h = open("data/haystacks/" + path, "rb").read()
        if span:
            # rebar's `line-start`/`line-end`: lines through their `\n`, as bstr's
            # `lines_with_terminator` gives them.
            a, b = (int(x) for x in span.split("-"))
            ls = h.split(b"\n")
            ls = [l + b"\n" for l in ls[:-1]] + ([ls[-1]] if ls[-1] else [])
            h = b"".join(ls[a:b])
    open(os.path.join(prep, name + ".pat"), "w", encoding="utf-8").write(pat)
    open(os.path.join(prep, name + ".hay"), "wb").write(h)
    print(name, model, rounds, count, len(h))
EOF
)
[ -n "$rows" ] || {
    echo "run.sh: no benchmark selected" >&2
    exit 2
}

# The twin builds with cargo's own `--release` profile, what a user gets: a config file's profile
# (this repository's, a user-wide one) overrides the manifest's and the environment overrides
# both, so the keys those files set are restated at cargo's defaults.
export RUSTC_WRAPPER='' CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_INCREMENTAL=false
(cd rust && cargo fetch --locked -q)
for cpu in $CPUS; do
    mkdir -p "$OUT/$cpu"
    case $cpu in
    baseline) wflags=(-O) rflags= ;;
    native) wflags=(-O --target-cpu native) rflags="-C target-cpu=native" ;;
    *)
        echo "run.sh: CPUS holds baseline or native, not $cpu" >&2
        exit 2
        ;;
    esac
    "$WEIR" build "${wflags[@]}" -o "$OUT/$cpu/weir" regex.weir
    (cd rust && RUSTFLAGS=$rflags CARGO_TARGET_DIR="$OUT/$cpu/rust-target" cargo build --release --locked --offline -q)
    cp "$OUT/$cpu/rust-target/release/regex" "$OUT/$cpu/rust"
done

load=$(cut -d ' ' -f 1 /proc/loadavg)
quiet=$(python3 -c "print(1 if $load < $LOAD_MAX else 0)")
echo "## bench/regex, $(date -u +%Y-%m-%d)"
echo
echo "- host: $(grep -m 1 '^model name' /proc/cpuinfo | sed 's/.*: //'), Linux $(uname -r); one-minute load $load at the start; measured on cpu $PIN"
echo "- weir: \`$WEIR\` ($("$WEIR" --version)), commit $WEIR_COMMIT"
echo "- $(rustc --version); $(clang --version | head -n 1); $(perf --version); $(hyperfine --version)"
echo "- crates: $(awk '/^name = /{n=$3} /^version = /{v=$3; if (n ~ /^"(regex|regex-automata|regex-syntax|aho-corasick|memchr)"$/) printf "%s %s, ", n, v}' rust/Cargo.lock | tr -d '"' | sed 's/, $//') (rust/Cargo.lock, default features)"
echo "- workloads: rebar $REV (benchmarks.tsv)"
echo "- instructions: \`perf stat -e instructions:u\` of n rounds less one round, over n − 1, per haystack byte (per compile for \`compile\`); median of $RUNS runs, spread = (max − min) / median"
if [ "$quiet" = 1 ]; then
    echo "- wall time: hyperfine medians of 10 runs after 2 warm-ups, n rounds less one, as MB/s of haystack (compiles per second for \`compile\`)"
else
    echo "- wall time: not measured, one-minute load $load is not below LOAD_MAX=$LOAD_MAX"
fi
echo

# run CPU PROG MODEL ROUNDS NAME [perf stat -x, -e instructions:u]: one run of a program, pinned,
# from OUT (a program reads paths beneath its working directory, and no symlink).
run() {
    local cpu=$1 prog=$2 model=$3 n=$4 name=$5
    shift 5
    (cd "$OUT" && taskset -c "$PIN" "$@" "./$cpu/$prog" "$model" "$n" "prep/$name.pat" "prep/$name.hay" </dev/null)
}

# counted: the sum of the instruction counts in `perf stat -x,` output on stdin.
counted() {
    awk -F, '$3 ~ /instructions/ && $1 ~ /^[0-9]+$/ { s += $1 } END { print s + 0 }'
}

# instr CPU PROG MODEL ROUNDS NAME PER: (I(n) − I(1)) / (n − 1) / PER over RUNS pairs of runs:
# the median and the spread. A hybrid CPU's perf prints a line per core type's PMU, the one the
# pinned program does not run on `<not counted>`: the counted lines are summed.
instr() {
    local cpu=$1 prog=$2 model=$3 n=$4 name=$5 per=$6 k vals=() a b
    for k in $(seq "$RUNS"); do
        a=$(run "$cpu" "$prog" "$model" "$n" "$name" perf stat -x, -e instructions:u 2>&1 >/dev/null | counted)
        b=$(run "$cpu" "$prog" "$model" 1 "$name" perf stat -x, -e instructions:u 2>&1 >/dev/null | counted)
        vals+=("$(python3 -c "print(($a - $b) / ($n - 1) / $per)")")
    done
    python3 - "${vals[@]}" <<'EOF'
import statistics, sys
v = [float(x) for x in sys.argv[1:]]
m = statistics.median(v)
print("%.3f %.1f%%" % (m, (max(v) - min(v)) / m * 100 if m else 0))
EOF
}

# wall CPU PROG MODEL ROUNDS NAME PER SCALE: PER / SCALE per second, from the hyperfine medians
# of n rounds and of one, over n − 1. Exits the script when hyperfine fails or its export holds
# no median wall time, so no cell is left empty.
wall() {
    local cpu=$1 prog=$2 model=$3 n=$4 name=$5 per=$6 scale=$7 j
    j=$(mktemp)
    if ! (cd "$OUT" && taskset -c "$PIN" hyperfine -N --style none --warmup 2 --runs 10 --export-json "$j" \
        "./$cpu/$prog $model $n prep/$name.pat prep/$name.hay" \
        "./$cpu/$prog $model 1 prep/$name.pat prep/$name.hay" </dev/null >/dev/null 2>&1); then
        rm -f "$j"
        echo "run.sh: $(hyperfine --version) failed on $name ($cpu, $prog)" >&2
        exit 1
    fi
    if ! python3 - "$j" "$n" "$per" "$scale" "$(hyperfine --version)" <<'EOF'
import json, sys

def hyperfine1_median(result):
    return result["median"]

def hyperfine2_wall_clock_median(result):
    clock = result["summary"]["time_wall_clock"]
    if clock["unit"] != "second":
        raise KeyError("time_wall_clock unit " + clock["unit"])
    return clock["median"]

def median_seconds(result):
    if "median" in result:
        return hyperfine1_median(result)
    return hyperfine2_wall_clock_median(result)

try:
    r = json.load(open(sys.argv[1]))["results"]
    first, one = median_seconds(r[0]), median_seconds(r[1])
except (KeyError, IndexError, TypeError) as e:
    sys.exit("run.sh: no median wall time in the export of %s (%r)" % (sys.argv[5], e))
n, per, scale = int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
d = (first - one) / (n - 1)
print("%.0f" % (per / d / scale) if d > 0 else "n/a")
EOF
    then
        rm -f "$j"
        exit 1
    fi
    rm -f "$j"
}

status=0
for cpu in $CPUS; do
    echo "### CPU=$cpu"
    echo
    echo "| benchmark | model | bytes | n | weir instr | rust instr | weir/rust | weir spread | rust spread | weir MB/s | rust MB/s | count |"
    echo "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|"
    while read -r name model n want bytes <&3; do
        w=$(run "$cpu" weir "$model" 2 "$name" 2>&1 | head -n 1 || true)
        r=$(run "$cpu" rust "$model" 2 "$name" 2>&1 | head -n 1 || true)
        if [ "$w" != "count $want" ] || [ "$r" != "count $want" ]; then
            echo "| $name | $model | $bytes | $n | | | | | | | | rebar $want, weir \`$w\`, rust \`$r\` |"
            status=1
            continue
        fi
        if [ "$model" = compile ]; then
            per=1000 wper=1 wscale=1 unit=" k"
        else
            per=$bytes wper=$bytes wscale=1e6 unit=""
        fi
        read -r wi ws <<<"$(instr "$cpu" weir "$model" "$n" "$name" "$per")"
        read -r ri rs <<<"$(instr "$cpu" rust "$model" "$n" "$name" "$per")"
        ratio=$(python3 -c "print('%.2f' % ($wi / $ri) if $ri > 0 else 'n/a')")
        if [ "$quiet" = 1 ]; then
            wt=$(wall "$cpu" weir "$model" "$n" "$name" "$wper" "$wscale")
            rt=$(wall "$cpu" rust "$model" "$n" "$name" "$wper" "$wscale")
        else
            wt="not measured (load $load)" rt="not measured (load $load)"
        fi
        echo "| $name | $model | $bytes | $n | $wi$unit | $ri$unit | $ratio | $ws | $rs | $wt | $rt | $want both |"
    done 3<<<"$rows"
    echo
done
echo "Instructions are per haystack byte, and thousands per compile (\`k\`) for \`compile\`, whose wall-time cells are compiles per second."
echo
echo "| program | weir bytes | rust bytes |"
echo "|---|---:|---:|"
for cpu in $CPUS; do
    echo "| $cpu | $(stat -c %s "$OUT/$cpu/weir") | $(stat -c %s "$OUT/$cpu/rust") |"
done
exit $status
