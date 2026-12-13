#!/usr/bin/env bash
# Runs bench/grep: wgrep (the package wgrep/) against ripgrep, bgrep and GNU grep (README.md).
# Fetches and checks bgrep and the Linux source tree, snapshots this repository, builds one large
# file, builds wgrep at the x86-64 baseline and for the host CPU, then measures every case of
# measure.py on every corpus and prints markdown. Exits 1 when wgrep's output differs from
# ripgrep's. Run from anywhere after `cargo build --release`, from a plain shell: a sandbox that
# intercepts `openat2` slows each open std::fs makes by a path of more than one name (the first
# table says whether this one does, and each wgrep row counts those opens with `strace`, when the
# host has it, and states what they cost there).
#   WEIR=path/to/weir (default target/release/weir); WEIR_COMMIT=the commit it was built from
#   OUT=dir for tools, corpora and binaries (default target/grep; about 3.5 GB)
#   RG=a ripgrep binary (default: 16.0.0's static x86-64 release fetched into OUT, its sha256
#     checked); GREP=the GNU grep to measure (default the first on PATH)
#   BGREP=a bgrep binary (default: 0.1.6 for x86-64-v3 fetched into OUT, its sha256 checked)
#   LINUX=a Linux source tree (default: linux-6.12 fetched into OUT, its sha256 checked)
#   CPUSET=the cpus the tools may use, whole cores (default every cpu this script may use)
#   PIN=the cpu of the one-thread runs (default CPUSET's first); PIPE=the cpu their output is
#     counted on (default CPUSET's first that is neither PIN nor its sibling)
#   JOBS=wgrep's threads in the parity runs (default CPUSET's count, what rg and bgrep take)
#   THREADS="2 4 8" the thread counts of the many-thread table (default 2, 4 and 8 below CPUSET's
#     count, and JOBS); a count k runs on CPUSET's first k cpus, every tool with `-j k`
#   ROUNDS=5 interleaved rounds of RUNS=3 hyperfine runs; PERF_RUNS=3 perf stat runs
#   ONLY="case …", CORPORA="linux weir weir-git big rust-src" to run some of them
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
OUT=$(realpath -m "${OUT:-$ROOT/target/grep}")
for tool in perf hyperfine taskset python3 cc curl sha256sum tar git; do
    command -v "$tool" >/dev/null || {
        echo "run.sh: required tool not found: $tool" >&2
        exit 2
    }
done
GREP=$(realpath "${GREP:-$(type -P grep)}")
CPUSET=${CPUSET:-$(python3 -c 'import os; print(",".join(str(c) for c in sorted(os.sched_getaffinity(0))))')}
read -r PIN PIPE COUNT <<<"$(python3 - "$CPUSET" "${PIN:-}" "${PIPE:-}" <<'EOF'
import sys
def cpus(spec):
    out = []
    for part in spec.split(","):
        lo, _, hi = part.partition("-")
        out += range(int(lo), int(hi or lo) + 1)
    return out
allowed = cpus(sys.argv[1])
pin = int(sys.argv[2]) if sys.argv[2] else allowed[0]
siblings = cpus(open("/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list" % pin).read().strip())
others = [c for c in allowed if c not in siblings]
pipe = int(sys.argv[3]) if sys.argv[3] else (others[0] if others else pin)
print(pin, pipe, len(allowed))
EOF
)"
JOBS=${JOBS:-$COUNT}
ROUNDS=${ROUNDS:-5}
RUNS=${RUNS:-3}
PERF_RUNS=${PERF_RUNS:-3}

# fetch URL SHA256 FILE: FILE, downloaded unless it is there with that sum.
fetch() {
    local url=$1 sum=$2 file=$3
    if [ -f "$file" ] && echo "$sum  $file" | sha256sum -c --status; then return; fi
    mkdir -p "$(dirname "$file")"
    curl -sfL -o "$file.part" "$url"
    if ! echo "$sum  $file.part" | sha256sum -c --status; then
        echo "run.sh: $url does not match its pinned sha256" >&2
        rm -f "$file.part"
        exit 1
    fi
    mv "$file.part" "$file"
}

# bgrep is another project's binary, run as downloaded: only on the corpora, as this user.
if [ -z "${BGREP:-}" ]; then
    fetch https://blood-lang.org/releases/bgrep/v0.1.6/bgrep-0.1.6-linux-x86_64.tar.gz \
        98baa97f09c4c5805562a5bb5db0e0f1c24b41622b5276e3953e4b36b3fed555 "$OUT/tools/bgrep-0.1.6-linux-x86_64.tar.gz"
    mkdir -p "$OUT/tools/bgrep"
    tar -xzf "$OUT/tools/bgrep-0.1.6-linux-x86_64.tar.gz" -C "$OUT/tools/bgrep"
    BGREP=$OUT/tools/bgrep/bgrep
fi
BGREP=$(realpath "$BGREP")

if [ -z "${RG:-}" ]; then
    fetch https://github.com/BurntSushi/ripgrep/releases/download/16.0.0/ripgrep-16.0.0-x86_64-unknown-linux-musl.tar.gz \
        54268ab4643c00a290a29b0086066d64b3f56236dd805ec64629a86f9bd29fd0 "$OUT/tools/ripgrep-16.0.0-x86_64-unknown-linux-musl.tar.gz"
    mkdir -p "$OUT/tools/rg"
    tar -xzf "$OUT/tools/ripgrep-16.0.0-x86_64-unknown-linux-musl.tar.gz" -C "$OUT/tools/rg" --strip-components=1
    RG=$OUT/tools/rg/rg
fi
RG=$(realpath "$RG")

if [ -z "${LINUX:-}" ]; then
    LINUX=$OUT/corpora/linux
    if [ ! -d "$LINUX" ]; then
        fetch https://cdn.kernel.org/pub/linux/kernel/v6.x/linux-6.12.tar.xz \
            b1a2562be56e42afb3f8489d4c2a7ac472ac23098f1ef1c1e40da601f54625eb "$OUT/tools/linux-6.12.tar.xz"
        mkdir -p "$OUT/corpora"
        tar -xJf "$OUT/tools/linux-6.12.tar.xz" -C "$OUT/corpora"
        mv "$OUT/corpora/linux-6.12" "$LINUX"
    fi
fi
LINUX=$(realpath "$LINUX")

# This repository as its commit holds it: no build output, no ignored file.
REPO_COMMIT=$(git -C "$ROOT" rev-parse HEAD)
REPO=$OUT/corpora/weir
if [ "$(cat "$REPO.commit" 2>/dev/null)" != "$REPO_COMMIT" ]; then
    rm -rf "$REPO"
    mkdir -p "$REPO"
    git -C "$ROOT" archive "$REPO_COMMIT" | tar -x -C "$REPO"
    echo "$REPO_COMMIT" >"$REPO.commit"
fi
# The same snapshot as a git checkout, a `.git` directory at its root (`git init` with no
# template: no hook, no exclude), where every tool reads `.gitignore` by default.
REPO_GIT=$OUT/corpora/weir-git
if [ "$(cat "$REPO_GIT.commit" 2>/dev/null)" != "$REPO_COMMIT" ]; then
    rm -rf "$REPO_GIT"
    mkdir -p "$REPO_GIT"
    git -C "$ROOT" archive "$REPO_COMMIT" | tar -x -C "$REPO_GIT"
    git init -q --template= "$REPO_GIT"
    echo "$REPO_COMMIT" >"$REPO_GIT.commit"
fi

# One file past the last-level cache, every C source and header of the tree in path order, and
# rebar's Rust source haystack.
FILES=$OUT/corpora/files
mkdir -p "$FILES"
if [ ! -f "$FILES/linux-c.txt" ]; then
    (cd "$LINUX" && find . -type f -name '*.[ch]' -print0 | LC_ALL=C sort -z | xargs -0 cat) >"$FILES/linux-c.txt.part"
    mv "$FILES/linux-c.txt.part" "$FILES/linux-c.txt"
fi
"$ROOT/bench/regex/fetch.sh"
cp -u "$ROOT/bench/regex/data/haystacks/rust-src-tools-3b0d4813.txt" "$FILES/rust-src.txt"

mkdir -p "$OUT/baseline" "$OUT/native"
"$WEIR" build -O -o "$OUT/baseline/wgrep" "$ROOT/wgrep/main.weir"
"$WEIR" build -O --target-cpu native -o "$OUT/native/wgrep" "$ROOT/wgrep/main.weir"
cc -O2 -pthread -o "$OUT/opens" "$HERE/opens.c"

load=$(cut -d ' ' -f 1 /proc/loadavg)
echo "## bench/grep, $(date -u +%Y-%m-%d)"
echo
echo "- host: $(grep -m 1 '^model name' /proc/cpuinfo | sed 's/.*: //'), Linux $(uname -r); one-minute load $load at the start"
echo "- cpus: one-thread runs on cpu $PIN with their output counted on cpu $PIPE; many-thread runs on cpus $CPUSET, wgrep with \`-j $JOBS\`"
echo "- weir: \`$WEIR\` ($("$WEIR" --version)), commit $WEIR_COMMIT; wgrep built \`-O\` and \`-O --target-cpu native\`"
echo "- ripgrep: \`$RG\`, $("$RG" --version | head -n 1), $("$RG" --version | grep -m 1 'simd(compile)')"
echo "- bgrep: \`$BGREP\`, $("$BGREP" --version | head -n 1), sha256 $(sha256sum "$BGREP" | cut -c1-16)…"
echo "- GNU grep: \`$GREP\`, $("$GREP" --version | head -n 1), locale \`${LC_ALL:-${LANG:-C}}\`"
echo "- $(hyperfine --version); $(perf --version); $(cc --version | head -n 1)"
echo "- corpora: Linux $(make -s -C "$LINUX" kernelversion 2>/dev/null || echo '?') ($(find "$LINUX" -type f | wc -l) files, $(du -sb "$LINUX" | cut -f1) bytes); this repository at $(git -C "$ROOT" rev-parse --short "$REPO_COMMIT") ($(find "$REPO" -type f | wc -l) files, $(du -sb "$REPO" | cut -f1) bytes); \`linux-c.txt\` $(stat -c %s "$FILES/linux-c.txt") bytes; \`rust-src.txt\` $(stat -c %s "$FILES/rust-src.txt") bytes"
echo "- the cases but \`ignoring\` search every file: rg and bgrep with \`--no-ignore --hidden\`, wgrep the same; the \`ignoring\` cases leave out what ignore files name and hidden names: rg and bgrep with \`--no-require-git --no-ignore-global --no-ignore-parent\`, wgrep with \`--no-require-git\`; \`ignoring-git\` the same in a git checkout (\`weir-git\`), rg and bgrep with \`--no-ignore-global --no-ignore-parent\`, wgrep with no flag; output piped to \`wc -c\`; warm page cache"
echo

# Ignore files: wgrep against ripgrep on fixture trees of gitignore's syntax.
status=0
echo "### Ignore files on fixture trees (parity.sh)"
echo
"$HERE/parity.sh" "$OUT/native/wgrep" "$RG" "$OUT/parity" || status=1
echo

export OUT PIN PIPE CPUSET JOBS THREADS ROUNDS RUNS PERF_RUNS RG GREP BGREP LINUX REPO REPO_GIT FILES
python3 "$HERE/measure.py" "$OUT" "$ROOT" || status=$?

echo "### Binaries"
echo
echo "| program | bytes |"
echo "|---|---:|"
echo "| wgrep, baseline | $(stat -c %s "$OUT/baseline/wgrep") |"
echo "| wgrep, native | $(stat -c %s "$OUT/native/wgrep") |"
echo "| rg | $(stat -c %s "$RG") |"
echo "| bgrep | $(stat -c %s "$BGREP") |"
exit "$status"
