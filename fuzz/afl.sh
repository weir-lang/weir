#!/usr/bin/env bash
# AFL++ campaigns over the targets in fuzz/src (`just fuzz`, `just fuzz-smoke`).
#   afl.sh run <target> <secs> <jobs>  one target on <jobs> cores (one -M, the rest -S) for <secs>
#                                      of wall time (0: until interrupted); output and findings
#                                      in target/afl/<target>
#   afl.sh smoke <secs>                every target side by side, one core each, seeded from
#                                      examples/ only (in target/afl/smoke)
#   afl.sh replay <target> <file>…     each file alone on the target's uninstrumented build
# `run` and `smoke` fail on a crash, a target that ran nothing, or a saved hang that, replayed
# alone once the campaign ended, still exceeds AFL's limit or crashes; every hang is listed.
# Targets: full, io, kernel (generator choice sequences, `generate <mode> every`), their
# `-accepted` forms (`generate <mode> accepted`), weir and w (program text, `text <syntax>`).
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
bin=$root/fuzz/target/release
replay_bin=$root/fuzz/target/replay/release
# AFL's per-input limit (`-t`), which a hang must still exceed when replayed alone. Flat: fuel
# bounds every run, but an instrumented exploration whose paths run out of fuel takes seconds
# (2.7 s for 64 paths, 3 out of fuel), so a hang is unbounded checker or interpreter work.
# `-t 10000+` would scale it down to the seeds' pace; a seed slower than this is skipped.
limit_ms=10000
out=$root/target/afl
targets=(full full-accepted io io-accepted kernel kernel-accepted weir w)

export AFL_SKIP_CPUFREQ=1 AFL_NO_UI=1 AFL_AUTORESUME=1
# A coredump handler in core_pattern delays crash reports, which afl-fuzz otherwise refuses.
export AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1

build() {
    if ! cargo afl --version >/dev/null 2>&1; then
        if [ "${WEIR_ALLOW_NO_AFL:-}" = 1 ]; then
            echo "afl: cargo-afl not installed, skipped (WEIR_ALLOW_NO_AFL=1)" >&2
            exit 0
        fi
        echo "afl: cargo-afl not installed (fuzz/README.md); WEIR_ALLOW_NO_AFL=1 skips" >&2
        exit 1
    fi
    # Without the wrapper: `kache` has served stale artifacts.
    (cd "$root/fuzz" && RUSTC_WRAPPER='' cargo afl build --release -q)
}

# The targets without AFL's instrumentation, for replaying hangs: the same code and assertions
# as `cargo afl build`'s, so a replay loses only the coverage map's cost and afl-fuzz's load.
build_replay() {
    (cd "$root/fuzz" && RUSTC_WRAPPER='' RUSTFLAGS='-C debug-assertions -C overflow-checks --cfg no_fuzzing' \
        cargo build --release -q --target-dir target/replay)
}

# Seeds for the text target from the files given: each as an unchanged edit, `src NUL src`, so a
# mutation of either side is an edit of the program; and the dictionary of their words.
text_inputs() {
    local syntax=$1 dir=$2
    shift 2
    rm -rf "$dir"
    mkdir -p "$dir/seeds"
    local f
    for f in "$@"; do
        { cat "$f"; printf '\0'; cat "$f"; } >"$dir/seeds/$(basename "$f")"
    done
    "$bin/dict" "$@" >"$dir/$syntax.dict"
}

# Sets `cmd`, target $1's command line with its binaries in $2.
command_of() {
    case $1 in
        full | io | kernel) cmd=("$2/generate" "$1" every) ;;
        full-accepted | io-accepted | kernel-accepted) cmd=("$2/generate" "${1%-accepted}" accepted) ;;
        weir | w) cmd=("$2/text" "$1") ;;
        *) known "$1" ;;
    esac
}

# Sets `cmd` (the target's command line), `seeds` and `dict` (empty for none) for target $1 whose
# text inputs live in $2; $3 is `full` or `smoke`, which text seeds to take.
spec() {
    local target=$1 dir=$2 which=$3
    command_of "$target" "$bin"
    dict=
    case $target in
        weir | w)
            local files
            if [ "$which" = smoke ]; then
                if [ "$target" = w ]; then files=("$root"/examples/core/*.w); else files=("$root"/examples/*.weir); fi
            elif [ "$target" = weir ]; then
                files=("$root"/tests/surface/{accept,reject}/*.weir "$root"/examples/*.weir)
            else
                files=("$root"/tests/corpus/{accept,reject}/*.w "$root"/examples/core/*.w)
            fi
            text_inputs "$target" "$dir/in" "${files[@]}"
            seeds=$dir/in/seeds
            dict=$dir/in/$target.dict
            ;;
        *) seeds=$root/fuzz/seeds ;;
    esac
}

# Exits 2 unless $1 names a target.
known() {
    local t
    for t in "${targets[@]}"; do
        [ "$t" = "$1" ] && return 0
    done
    echo "afl: unknown target \`$1\` (one of: ${targets[*]})" >&2
    exit 2
}

# afl-fuzz instance $3 (`-M m` or `-S sN`) of the target `spec` set, into $1/out (its log
# $1/<name>.log), for $2 seconds.
instance() {
    local dir=$1 secs=$2
    shift 2
    local args=(-i "$seeds" -o "$dir/out" -t "$limit_ms" "$@")
    [ -n "$dict" ] && args+=(-x "$dict")
    [ "$secs" -gt 0 ] && args+=(-V "$secs")
    cargo afl fuzz "${args[@]}" -- "${cmd[@]}" >"$dir/${*: -1}.log" 2>&1
}

# Replays target $1's inputs $2… one at a time on its uninstrumented build under AFL's limit, so
# a hang afl-fuzz saved on a loaded machine is told from one the input causes (docs/process.md
# §8). Fails when one still exceeds the limit or crashes; one that finishes passes, reported
# as not reproduced alone.
replay() {
    local target=$1 status=0 f c start ms
    shift
    if ! build_replay; then
        echo "afl: the uninstrumented build (fuzz/target/replay) failed" >&2
        return 1
    fi
    command_of "$target" "$replay_bin"
    for f in "$@"; do
        c=0
        start=$(date +%s%N)
        timeout -k 5 "$((limit_ms / 1000))" "${cmd[@]}" <"$f" >/dev/null 2>&1 || c=$?
        ms=$((($(date +%s%N) - start) / 1000000))
        case $c in
            0) echo "  not reproduced alone ($ms ms): $f" ;;
            124 | 137)
                echo "  reproduced alone (over $limit_ms ms): $f"
                status=1
                ;;
            *)
                echo "  crashed alone (exit $c, $ms ms; \`${cmd[*]} < $f\`): $f"
                status=1
                ;;
        esac
    done
    return $status
}

# One line per instance directory of $1 (target $2) from its fuzzer_stats; fails when one
# saved a crash, ran no input, or saved a hang that `replay` reproduces. Lists every hang.
report() {
    local status=0 s dir name
    for s in "$1"/out/*/fuzzer_stats; do
        dir=$(dirname "$s")
        name=$(basename "$dir")
        local execs crashes hangs speed
        execs=$(awk '$1 == "execs_done" {print $3}' "$s")
        crashes=$(awk '$1 == "saved_crashes" {print $3}' "$s")
        hangs=$(awk '$1 == "saved_hangs" {print $3}' "$s")
        speed=$(awk '$1 == "execs_per_sec" {print $3}' "$s")
        echo "afl: $2 $name: $execs execs ($speed/s), $crashes crashes, $hangs hangs"
        if [ "$crashes" != 0 ]; then
            printf '  %s\n' "$dir"/crashes/id:*
            status=1
        fi
        if [ "$hangs" != 0 ]; then
            replay "$2" "$dir"/hangs/id:* || status=1
        fi
        if [ "$execs" = 0 ]; then
            echo "  ran no input: see $1/$name.log" >&2
            status=1
        fi
    done
    return $status
}

run() {
    local target=$1 secs=$2 jobs=$3
    local dir=$out/$target
    mkdir -p "$dir"
    spec "$target" "$dir" full
    local pids=() j
    for ((j = 0; j < jobs; j++)); do
        if [ "$j" = 0 ]; then
            instance "$dir" "$secs" -M m &
        else
            instance "$dir" "$secs" -S "s$j" &
        fi
        pids+=($!)
    done
    trap 'kill "${pids[@]}" 2>/dev/null' INT TERM
    local status=0 p
    for p in "${pids[@]}"; do
        wait "$p" || status=1
    done
    report "$dir" "$target" || status=1
    return $status
}

smoke() {
    local secs=$1
    rm -rf "$out/smoke"
    local pids=() t
    for t in "${targets[@]}"; do
        mkdir -p "$out/smoke/$t"
        spec "$t" "$out/smoke/$t" smoke
        instance "$out/smoke/$t" "$secs" -M m &
        pids+=($!)
    done
    local status=0 i
    for i in "${!pids[@]}"; do
        if ! wait "${pids[$i]}"; then
            echo "afl: ${targets[$i]}: afl-fuzz failed: see $out/smoke/${targets[$i]}/m.log" >&2
            status=1
        fi
    done
    for t in "${targets[@]}"; do
        report "$out/smoke/$t" "$t" || status=1
    done
    return $status
}

case ${1:-} in
    run)
        [ $# = 4 ] || { echo "usage: afl.sh run <target> <secs> <jobs>" >&2; exit 2; }
        known "$2"
        build
        run "$2" "$3" "$4"
        ;;
    smoke)
        [ $# = 2 ] || { echo "usage: afl.sh smoke <secs>" >&2; exit 2; }
        build
        smoke "$2"
        ;;
    replay)
        [ $# -ge 3 ] || { echo "usage: afl.sh replay <target> <file>…" >&2; exit 2; }
        known "$2"
        target=$2
        shift 2
        replay "$target" "$@"
        ;;
    *)
        echo "usage: afl.sh run <target> <secs> <jobs> | afl.sh smoke <secs> | afl.sh replay <target> <file>…" >&2
        exit 2
        ;;
esac
