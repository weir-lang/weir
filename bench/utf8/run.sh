#!/usr/bin/env bash
# Instructions per byte of one UTF-8 validation (decisions 7450–7459): `utf8.weir`, built with
# `weir build -O --target-cpu native`, against its Rust twin (rust/: `std::str::from_utf8`,
# `simdutf8::compat::from_utf8` and `simdutf8::basic::from_utf8`, built with
# `-C target-cpu=native`), for each text class at each length. A row's figure is
# (instructions at R rounds - at 0 rounds) / (R * len), user space (`perf stat -e
# instructions:u`), with R * len about 64 MiB and R at least 2000. It holds the round loop's
# own instructions, which the `loop` rows measure alone (a round that takes the length).
# Prints markdown. Run from anywhere after `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir for binaries (default target/utf8)
#   LENS="4 12 …" the lengths (default 4 12 32 64 256 1048576)
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WEIR=$(realpath "${WEIR:-$ROOT/target/release/weir}")
OUT=$(realpath -m "${OUT:-$ROOT/target/utf8}")
LENS=${LENS:-4 12 32 64 256 1048576}
mkdir -p "$OUT"
cd "$ROOT/bench/utf8"

export RUSTC_WRAPPER='' CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_INCREMENTAL=false
export RUSTFLAGS="-C target-cpu=native"
(cd rust && CARGO_TARGET_DIR="$OUT/rust-target" cargo build --release --offline -q)
"$WEIR" build -O --target-cpu native -o "$OUT/utf8" utf8.weir
RUST="$OUT/rust-target/release/utf8_bench"

count() { perf stat -x, -e instructions:u "$@" 2>&1 >/dev/null | "$ROOT/bench/perf_counted.sh" instructions:u; }
# The sum both sides print for `rounds` rounds, checked once per cell.
same() {
    local w r
    w=$(WEIR_RT=--report "$OUT/utf8" 0 "$2" "$3" 100 | sed -n 's/^outcome: value //p')
    r=$("$RUST" "$1" "$2" "$3" 100)
    [ "$w" = "$r" ] || { echo "run.sh: weir printed $w, rust ($1) $r, class $2 length $3" >&2; exit 1; }
}
per_byte() { # len cmd… (the class, length and rounds follow cmd)
    local len=$1 n a z
    shift
    n=$((67108864 / len))
    [ "$n" -lt 2000 ] && n=2000
    a=$(count "$@" "$len" "$n")
    z=$(count "$@" "$len" 0)
    python3 -c "print('%.3f' % (($a - $z) / ($n * $len)))"
}

echo "- host: $(grep -m 1 '^model name' /proc/cpuinfo | sed 's/.*: //'); $(cd rust && rustc --version); $(clang --version | head -n 1)"
echo
printf "| class | side |"
for l in $LENS; do printf " %s |" "$l"; done
echo
printf "|---|---|"
for l in $LENS; do printf -- "---|"; done
echo
names=(ASCII two-byte three-byte four-byte)
for class in 0 1 2 3; do
    for side in weir std compat basic; do
        printf "| %s | %s |" "${names[$class]}" "$side"
        for l in $LENS; do
            [ "$side" = weir ] && same compat "$class" "$l"
            if [ "$side" = weir ]; then
                v=$(per_byte "$l" "$OUT/utf8" 0 "$class")
            else
                v=$(per_byte "$l" "$RUST" "$side" "$class")
            fi
            printf " %s |" "$v"
        done
        echo
    done
done
for side in weir rust; do
    printf "| loop | %s |" "$side"
    for l in $LENS; do
        if [ "$side" = weir ]; then
            v=$(per_byte "$l" "$OUT/utf8" 1 0)
        else
            v=$(per_byte "$l" "$RUST" none 0)
        fi
        printf " %s |" "$v"
    done
    echo
done
