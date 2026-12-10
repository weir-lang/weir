#!/usr/bin/env bash
# Line splitting and byte search on short and long lines (README.md, decisions 12480–12489):
# `lines.weir` built by each `weir` of WEIRS, at the x86-64 baseline (`weir build -O`) and for
# the host (`--target-cpu native`), walks about 4 MiB of lines of each length of LENS, ending
# in `\n` and in `\r\n`, through `std::bytes::lines` (`lines`), a plain byte loop (`plain`) and
# base 0f03e5e63's `lines` (`before`: one `split_once`, so one `std::scan::find`, per line),
# and calls `std::scan::find` once per line on lines of each length of DISTS (`find`: the
# needle that far from where each call starts). Checks that the walks agree on every input,
# then prints markdown: user instructions per input byte of a walk (per call of `find`),
# (I(ROUNDS + 1) − I(1)) / ROUNDS, the median of RUNS; cycles the same way, the runs of every
# `weir` and every walk of one cell interleaved, only when the one-minute load is below
# LOAD_MAX; and the instructions of `weir check lines.weir` per `weir`. Every cell must be a
# number, or the script fails. Run from anywhere after building `weir`.
#   WEIRS=name=path,… (default tip=target/release/weir; a `weir` embeds its std, so name one
#     built from each tree: e.g. WEIRS=base=../weir-base/target/release/weir,tip=target/…)
#   CPUS="baseline native" (default both); LENS="1 5 40 80 1024 65536"; DISTS="0 1 4 8 16 64 4096"
#   ROUNDS=16 RUNS=3; PIN=cpu the runs are pinned to (default the lowest this script may use)
#   LOAD_MAX=4: at or above this one-minute load, cycles are not measured
#   OUT=dir for binaries (default target/lines-bench)
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
WEIRS=${WEIRS:-tip=$ROOT/target/release/weir}
CPUS=${CPUS:-baseline native}
LENS=${LENS:-1 5 40 80 1024 65536}
DISTS=${DISTS:-0 1 4 8 16 64 4096}
ROUNDS=${ROUNDS:-16}
RUNS=${RUNS:-3}
LOAD_MAX=${LOAD_MAX:-4}
PIN=${PIN:-$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')}
OUT=$(realpath -m "${OUT:-$ROOT/target/lines-bench}")
for tool in perf taskset python3; do
    command -v "$tool" >/dev/null || {
        echo "run.sh: required tool not found: $tool" >&2
        exit 2
    }
done

names=()
declare -A weir
IFS=, read -ra pairs <<<"$WEIRS"
for p in "${pairs[@]}"; do
    n=${p%%=*}
    names+=("$n")
    weir[$n]=$(realpath "${p#*=}")
done
for n in "${names[@]}"; do
    for cpu in $CPUS; do
        case $cpu in
        baseline) flags=(-O) ;;
        native) flags=(-O --target-cpu native) ;;
        *)
            echo "run.sh: CPUS holds baseline or native, not $cpu" >&2
            exit 2
            ;;
        esac
        mkdir -p "$OUT/$n/$cpu"
        "${weir[$n]}" build "${flags[@]}" -o "$OUT/$n/$cpu/lines" "$HERE/lines.weir"
    done
done

walks=(lines plain before)
code() { case $1 in lines) echo 0 ;; plain) echo 1 ;; before) echo 2 ;; find) echo 3 ;; esac; }
# bin NAME CPU WALK LEN CRLF ROUNDS [cmd…]: one pinned run.
bin() {
    local n=$1 cpu=$2 w=$3 len=$4 crlf=$5 r=$6
    shift 6
    taskset -c "$PIN" "$@" "$OUT/$n/$cpu/lines" "$(code "$w")" "$len" "$crlf" "$r" </dev/null
}
num() { # fails on anything but a number
    [[ $1 =~ ^-?[0-9]+(\.[0-9]+)?$ ]] || {
        echo "run.sh: not a number: '$1' ($2)" >&2
        exit 1
    }
    echo "$1"
}
counter() { # EVENT NAME CPU WALK LEN CRLF ROUNDS: the event's user count of one run
    local e=$1
    shift
    num "$(bin "$@" perf stat -x, -e "$e:u" 2>&1 >/dev/null | awk -F, -v e="$e:u" '$3 == e { print $1 }')" "$e $*"
}
# unit LEN CRLF WALK: what a figure is per, read from the program's own count of lines.
unit() {
    local out count
    out=$(bin "${names[0]}" "${CPUS%% *}" "$3" "$1" "$2" 1)
    count=${out##* }
    if [ "$3" = find ]; then echo "$count"; else echo $((count * ($1 + 1 + $2))); fi
}
median() { python3 -c 'import statistics, sys; print(statistics.median(float(x) for x in sys.argv[1:]))' "$@"; }
per() { python3 -c "print('%.3f' % (($1 - $2) / $ROUNDS / $3))"; }

# The walks agree on every input (`find` only where lines end in `\n` alone, since it keeps
# the `\r`), under every `weir` and build.
for n in "${names[@]}"; do
    for cpu in $CPUS; do
        for crlf in 0 1; do
            for len in $LENS; do
                want=$(bin "$n" "$cpu" plain "$len" "$crlf" 1)
                for w in lines before; do
                    got=$(bin "$n" "$cpu" "$w" "$len" "$crlf" 1)
                    [ "$got" = "$want" ] || {
                        echo "run.sh: $n $cpu $w printed '$got', plain '$want' (len $len, crlf $crlf)" >&2
                        exit 1
                    }
                done
            done
        done
        for d in $DISTS; do
            want=$(bin "$n" "$cpu" plain "$d" 0 1)
            got=$(bin "$n" "$cpu" find "$d" 0 1)
            [ "$got" = "$want" ] || {
                echo "run.sh: $n $cpu find printed '$got', plain '$want' (distance $d)" >&2
                exit 1
            }
        done
    done
done

load=$(cut -d ' ' -f 1 /proc/loadavg)
quiet=$(python3 -c "print(1 if $load < $LOAD_MAX else 0)")
echo "## bench/lines, $(date -u +%Y-%m-%d)"
echo
echo "- host: $(grep -m 1 '^model name' /proc/cpuinfo | sed 's/.*: //'), Linux $(uname -r); one-minute load $load at the start; runs pinned to cpu $PIN"
for n in "${names[@]}"; do echo "- \`$n\`: \`${weir[$n]}\`"; done
echo "- $(clang --version | head -n 1); $(perf --version)"
echo "- instructions: \`perf stat -e instructions:u\`, (I($((ROUNDS + 1)) rounds) − I(1)) / $ROUNDS per input byte (per call for \`find\`), median of $RUNS"
if [ "$quiet" = 1 ]; then
    echo "- cycles: \`cycles:u\` the same way, every \`weir\`'s and walk's runs of a cell interleaved, median of $RUNS"
else
    echo "- cycles: not measured, one-minute load $load is not below LOAD_MAX=$LOAD_MAX"
fi

# cell EVENT CPU WALK LEN CRLF: one figure for every `weir`, in the order of `names`, each the
# median of RUNS; the runs of every `weir` interleaved round by round.
cell() {
    local e=$1 cpu=$2 w=$3 len=$4 crlf=$5 u k n a b
    declare -A vals
    u=$(unit "$len" "$crlf" "$w")
    for k in $(seq "$RUNS"); do
        for n in "${names[@]}"; do
            a=$(counter "$e" "$n" "$cpu" "$w" "$len" "$crlf" $((ROUNDS + 1)))
            b=$(counter "$e" "$n" "$cpu" "$w" "$len" "$crlf" 1)
            vals[$n]+=" $(per "$a" "$b" "$u")"
        done
    done
    for n in "${names[@]}"; do
        # shellcheck disable=SC2086
        a=$(median ${vals[$n]})
        a=$(num "$a" "$e $cpu $w $len $crlf")
        printf ' %s |' "$a"
    done
}

events=(instructions)
[ "$quiet" = 1 ] && events+=(cycles)
for e in "${events[@]}"; do
    for cpu in $CPUS; do
        echo
        echo "### $e per byte, $cpu"
        echo
        printf '| walk | ending |'
        for len in $LENS; do for n in "${names[@]}"; do printf ' %s %s |' "$len" "$n"; done; done
        echo
        printf '|---|---|'
        for len in $LENS; do for n in "${names[@]}"; do printf -- '---|'; done; done
        echo
        for w in "${walks[@]}"; do
            for crlf in 0 1; do
                if [ "$crlf" = 1 ]; then printf '| %s | `\\r\\n` |' "$w"; else printf '| %s | `\\n` |' "$w"; fi
                for len in $LENS; do cell "$e" "$cpu" "$w" "$len" "$crlf"; done
                echo
            done
        done
        echo
        echo "### \`find\`, $e per call by distance to the needle, $cpu"
        echo
        printf '| walk |'
        for d in $DISTS; do for n in "${names[@]}"; do printf ' %s %s |' "$d" "$n"; done; done
        echo
        printf '|---|'
        for d in $DISTS; do for n in "${names[@]}"; do printf -- '---|'; done; done
        echo
        printf '| find |'
        for d in $DISTS; do cell "$e" "$cpu" find "$d" 0; done
        echo
    done
done

echo
echo "### \`weir check lines.weir\`, instructions"
echo
printf '|'
for n in "${names[@]}"; do printf ' %s |' "$n"; done
echo
printf '|'
for n in "${names[@]}"; do printf -- '---|'; done
echo
printf '|'
for n in "${names[@]}"; do
    vals=()
    for k in $(seq "$RUNS"); do
        vals+=("$(num "$(taskset -c "$PIN" perf stat -x, -e instructions:u "${weir[$n]}" check "$HERE/lines.weir" 2>&1 >/dev/null | awk -F, '$3 == "instructions:u" { print $1 }')" "check $n")")
    done
    a=$(median "${vals[@]}")
    a=$(num "$a" "check $n")
    printf ' %s |' "$a"
done
echo
