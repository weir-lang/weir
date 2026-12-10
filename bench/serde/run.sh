#!/usr/bin/env bash
# Builds bench/serde's three Weir programs with `weir build -O` and their Rust twin (serde_json,
# simd-json, sonic-rs, bincode 1.3), checks that each (input, op) pair prints the same outcome on
# both sides, checks that twitter's JSON and binary re-encodings are byte-identical to serde_json's
# and bincode's, reports where simd-json's and sonic-rs's outcomes and encodings differ from
# serde_json's, and measures: user instructions per document (perf stat), throughput (hyperfine)
# and cycles when the host is quiet, binary sizes and build times. Prints markdown. Run from
# anywhere after `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir for binaries (default target/serde)
#   CPU=baseline (default: x86-64, as `weir build -O` and rustc build) or CPU=native (Weir with
#     `--target-cpu native`, Rust with `RUSTFLAGS=-C target-cpu=native`); binaries go to OUT/CPU.
#     RUSTFLAGS is set here, empty at the baseline, so neither the caller's nor a config file's
#     flags reach the twin.
#   LOAD_MAX=4: above this one-minute load, wall time and cycles are skipped (instructions only)
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WEIR=$(realpath "${WEIR:-$ROOT/target/release/weir}")
CPU=${CPU:-baseline}
OUT=$(realpath -m "${OUT:-$ROOT/target/serde}")/$CPU
LOAD_MAX=${LOAD_MAX:-4}
INPUTS=(canada citm_catalog twitter)
OPS=(json-decode json-encode bin-encode bin-decode)
# The suffix each Rust binary takes after a JSON op for the libraries besides serde_json, and the
# column it fills; serde_json's column (`serde`) is bincode's for the binary ops.
declare -A LIBNAME=([-simdjson]=simd-json [-sonic]=sonic-rs)
libs() { case $1 in json-*) echo -simdjson -sonic ;; esac; }
WFLAGS=(-O)
case $CPU in
baseline) export RUSTFLAGS= ;;
native)
    WFLAGS+=(--target-cpu native)
    export RUSTFLAGS="-C target-cpu=native"
    ;;
*)
    echo "run.sh: CPU is baseline or native, not $CPU" >&2
    exit 2
    ;;
esac
mkdir -p "$OUT"
"$ROOT/bench/serde/fetch.sh"
cd "$ROOT/bench/serde"
mkdir -p out

now() { date +%s.%N; }
secs() { python3 -c "print('%.2f' % ($2 - $1))"; }

# Rust: every dependency from scratch in a fresh target directory, then the crate alone. The
# environment restates the manifest's profile over any config file's (bench/kernels/run.sh).
export RUSTC_WRAPPER='' CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_INCREMENTAL=false
RT="$OUT/rust-target"
rm -rf "$RT"
t0=$(now)
(cd rust && CARGO_TARGET_DIR="$RT" cargo build --release --offline -q)
t1=$(now)
touch rust/src/lib.rs
(cd rust && CARGO_TARGET_DIR="$RT" cargo build --release --offline -q)
t2=$(now)
rust_full=$(secs "$t0" "$t1")
rust_crate=$(secs "$t1" "$t2")

declare -A WBUILD
for b in "${INPUTS[@]}"; do
    s=$(now)
    "$WEIR" build "${WFLAGS[@]}" -o "$OUT/$b" "$b.weir"
    WBUILD[$b]=$(secs "$s" "$(now)")
done

W() { "$OUT/$1" "${@:2}"; }
R() { "$RT/release/$1" "${@:2}"; }

echo "## Configuration: CPU=$CPU"
echo
rf=empty
[ -z "$RUSTFLAGS" ] || rf="\`$RUSTFLAGS\`"
echo "- Weir: \`weir build ${WFLAGS[*]}\`; Rust: \`-O2\`, one codegen unit, no LTO, RUSTFLAGS $rf"
echo "- host: $(grep -m 1 '^model name' /proc/cpuinfo | sed 's/.*: //')"
echo "- $(cd rust && rustc --version); $(clang --version | head -n 1)"
echo "- crates: $(awk '/^name = /{n=$3} /^version = /{v=$3; if (n ~ /^"(serde|serde_json|simd-json|sonic-rs|bincode)"$/) printf "%s %s, ", n, v}' rust/Cargo.lock | tr -d '"' | sed 's/, $//')"
echo

# Same outcome, op by op, over three rounds: Weir against serde_json (or bincode), which must
# agree; simd-json and sonic-rs against serde_json, reported.
status=0
declare -A AGREE
for b in "${INPUTS[@]}"; do
    for op in "${OPS[@]}"; do
        w=$(W "$b" "$op" 3 "data/$b.json" 2>&1 | head -n 1 || true)
        r=$(R "$b" "$op" 3 "data/$b.json" | head -n 1)
        if [ "$w" = "$r" ]; then
            AGREE[$b.$op]=yes
        else
            AGREE[$b.$op]="no: weir \`$w\`, rust \`$r\`"
            status=1
        fi
        for l in $(libs "$op"); do
            x=$(R "$b" "$op$l" 3 "data/$b.json" | head -n 1)
            if [ "$x" != "$r" ]; then
                AGREE[$b.$op]+="; ${LIBNAME[$l]} differs (\`$x\`)"
            fi
        done
    done
done

# Byte identity: the document decoded and re-encoded by each side.
first_diff() { # ours theirs our-name their-name
    python3 - "$@" <<'EOF'
import os, sys
if not os.path.exists(sys.argv[1]):
    print("the %s program wrote nothing" % sys.argv[3])
    sys.exit(1)
a, b = open(sys.argv[1], 'rb').read(), open(sys.argv[2], 'rb').read()
if a == b:
    print("identical (%d bytes)" % len(a))
else:
    i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
    print("differ at byte %d of %d/%d: %s %r, %s %r" % (i, len(a), len(b), sys.argv[3], a[max(0, i - 40):i + 40], sys.argv[4], b[max(0, i - 40):i + 40]))
    sys.exit(1)
EOF
}
echo "## Byte identity"
echo
for kind in json bin; do
    rm -f "out/twitter.weir.$kind"
    W twitter "$kind-write" 1 data/twitter.json "out/twitter.weir.$kind" >/dev/null 2>&1 || true
    R twitter "$kind-write" 1 data/twitter.json "out/twitter.rust.$kind" >/dev/null
    if res=$(first_diff "out/twitter.weir.$kind" "out/twitter.rust.$kind" weir rust); then :; else status=1; fi
    if [ "$kind" = json ]; then what='`to_json` against `serde_json::to_vec`'; else what='`to_bytes` against `bincode::serialize`'; fi
    echo "- twitter.json decoded, then $what: $res"
done
# The other libraries' encoders against serde_json's, reported (they need not agree).
for b in "${INPUTS[@]}"; do
    R "$b" json-write 1 "data/$b.json" "out/$b.rust.json" >/dev/null
    for l in -simdjson -sonic; do
        R "$b" "json-write$l" 1 "data/$b.json" "out/$b.rust$l.json" >/dev/null
        res=$(first_diff "out/$b.rust$l.json" "out/$b.rust.json" "${LIBNAME[$l]}" serde_json || true)
        echo "- $b.json decoded, then \`${LIBNAME[$l]}::to_vec\` against \`serde_json::to_vec\`: $res"
    done
done
echo

# Sizes of what each round processes: the JSON input for a JSON decode, the output for an
# encode, the bincode document for a binary decode.
declare -A BYTES
for b in "${INPUTS[@]}"; do
    R "$b" bin-write 1 "data/$b.json" "out/$b.rust.bin" >/dev/null
    BYTES[$b.json-decode]=$(stat -c %s "data/$b.json")
    BYTES[$b.json-encode]=$(stat -c %s "out/$b.rust.json")
    BYTES[$b.bin-encode]=$(stat -c %s "out/$b.rust.bin")
    BYTES[$b.bin-decode]=$(stat -c %s "out/$b.rust.bin")
done
rounds() { case $1 in json-*) echo 50 ;; *) echo 200 ;; esac; }

load=$(cut -d ' ' -f 1 /proc/loadavg)
quiet=$(python3 -c "print(1 if $load < $LOAD_MAX else 0)")

# Per document: (N rounds − 1 round) / (N − 1), so reading the file and the setup decode cancel.
# hyperfine medians over 10 runs after 2 warmups; perf stat means over 3 runs.
wall() { # n cmd...
    local j n=$1
    shift
    j=$(mktemp)
    hyperfine -N --style none --warmup 2 --runs 10 --export-json "$j" "$* $n" "$* 1" >/dev/null 2>&1
    python3 - "$j" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))["results"]
print("%.6f %.6f" % (r[0]["median"], r[1]["median"]))
EOF
    rm -f "$j"
}
counts() { # n cmd... -> instructions cycles at n, at 1
    local n=$1
    shift
    for k in "$n" 1; do
        perf stat -x, -e instructions:u,cycles:u -r 3 "$@" "$k" 2>&1 >/dev/null | python3 -c "
import sys
v = {}
for l in sys.stdin:
    f = l.split(',')
    if len(f) > 2 and f[0].replace('.', '').isdigit():
        v[f[2].split(':')[0]] = float(f[0])
print(v.get('instructions', 0), v.get('cycles', 0), end=' ')"
    done
    echo
}
ratio() { python3 -c "print('%.2f' % ($1 / $2) if '$2' != 'n/a' and $2 > 0 else 'n/a')" 2>/dev/null || echo n/a; }

echo "## Instructions per document, CPU=$CPU"
echo
echo "One-minute load at the start: $load. Millions of user instructions per document; \`serde\` is serde_json for the JSON ops and bincode for the binary ones."
if [ "$quiet" != 1 ]; then
    echo "Load is not below $LOAD_MAX: wall time and cycles are not measured."
fi
echo
echo "| input | op | MB/doc | N | weir | serde | simd-json | sonic-rs | weir/serde | weir/simd-json | weir/sonic-rs | outcomes agree |"
echo "|---|---|---|---|---|---|---|---|---|---|---|---|"
declare -A TIMES
for b in "${INPUTS[@]}"; do
    for op in "${OPS[@]}"; do
        n=$(rounds "$op")
        bytes=${BYTES[$b.$op]}
        per() { python3 -c "print('%.2f' % (($1 - $2) / ($n - 1) / 1e6))"; }
        rate() { python3 -c "d = ($1 - $2) / ($n - 1); print('%.0f' % ($bytes / d / 1e6) if d > 0 else 'n/a')"; }
        mb=$(python3 -c "print('%.3f' % ($bytes / 1e6))")
        declare -A I=() C=() T=()
        for who in weir serde $(libs "$op"); do
            # The input path goes before the rounds count `wall`/`counts` append, so wrap the binaries.
            if [ "$who" = weir ]; then
                printf '#!/bin/sh\nexec %q %q "$1" %q\n' "$OUT/$b" "$op" "data/$b.json" >"$OUT/x.sh"
                key=weir
            elif [ "$who" = serde ]; then
                printf '#!/bin/sh\nexec %q %q "$1" %q\n' "$RT/release/$b" "$op" "data/$b.json" >"$OUT/x.sh"
                key=serde
            else
                printf '#!/bin/sh\nexec %q %q "$1" %q\n' "$RT/release/$b" "$op$who" "data/$b.json" >"$OUT/x.sh"
                key=${LIBNAME[$who]}
            fi
            chmod +x "$OUT/x.sh"
            read -r iN cN i1 c1 <<<"$(counts "$n" "$OUT/x.sh")"
            I[$key]=$(per "$iN" "$i1")
            C[$key]=$(per "$cN" "$c1")
            if [ "$quiet" = 1 ]; then
                read -r tN t1 <<<"$(wall "$n" "$OUT/x.sh")"
                T[$key]=$(rate "$tN" "$t1")
            fi
        done
        for k in serde simd-json sonic-rs; do
            : "${I[$k]:=n/a}" "${C[$k]:=n/a}" "${T[$k]:=n/a}"
        done
        echo "| $b | $op | $mb | $n | ${I[weir]} | ${I[serde]} | ${I[simd-json]} | ${I[sonic-rs]} | $(ratio "${I[weir]}" "${I[serde]}") | $(ratio "${I[weir]}" "${I[simd-json]}") | $(ratio "${I[weir]}" "${I[sonic-rs]}") | ${AGREE[$b.$op]} |"
        if [ "$quiet" = 1 ]; then
            TIMES[$b.$op]="| $b | $op | ${T[weir]} | ${T[serde]} | ${T[simd-json]} | ${T[sonic-rs]} | ${C[weir]} | ${C[serde]} | ${C[simd-json]} | ${C[sonic-rs]} |"
        fi
        unset I C T
    done
done
rm -f "$OUT/x.sh"
echo
if [ "$quiet" = 1 ]; then
    echo "## Throughput (MB/s, hyperfine medians) and cycles per document (millions), CPU=$CPU"
    echo
    echo "| input | op | weir MB/s | serde MB/s | simd-json MB/s | sonic-rs MB/s | weir Mcyc | serde Mcyc | simd-json Mcyc | sonic-rs Mcyc |"
    echo "|---|---|---|---|---|---|---|---|---|---|"
    for b in "${INPUTS[@]}"; do
        for op in "${OPS[@]}"; do
            echo "${TIMES[$b.$op]}"
        done
    done
    echo
fi

echo "## Binary size and build time, CPU=$CPU"
echo
echo "| program | weir bytes | rust bytes | weir stripped | rust stripped | weir build s |"
echo "|---|---|---|---|---|---|"
for b in "${INPUTS[@]}"; do
    strip -o "$OUT/$b.stripped" "$OUT/$b"
    strip -o "$OUT/$b.rust.stripped" "$RT/release/$b"
    echo "| $b | $(stat -c %s "$OUT/$b") | $(stat -c %s "$RT/release/$b") | $(stat -c %s "$OUT/$b.stripped") | $(stat -c %s "$OUT/$b.rust.stripped") | ${WBUILD[$b]} |"
done
echo
echo "Rust twin (all three binaries, one crate, serde_json, simd-json, sonic-rs and bincode): $rust_full s from scratch with its dependencies, $rust_crate s for the crate alone."
exit $status
