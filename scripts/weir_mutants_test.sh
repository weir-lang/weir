#!/usr/bin/env bash
# The timeouts' rerun (decision 9910): the driver's own tests `rerun_catches_a_timeout` and
# `rerun_times_out_twice` (mutants/src/main.rs) pin its summary line and exit status when a timed-out
# mutant is caught on its rerun at a quarter of the jobs (exit 0) and when it times out again (exit
# 3, listed in timeout.txt and rerun.txt); then `mutants-owed` and `mutants-diff` over a stubbed
# driver that reports those two passes show the summary, the exit status (0, or 1 for `mutants-owed`
# and 3 for `mutants-diff`), `refs/weir/mutated` moved to HEAD both times, the listing marking
# the twice-timed-out mutant "(rerun after a timeout)", and the driver asked for the mutants since
# the base (`--since <base>`), which is what makes moved code owe nothing.
#
# What a mutant runs and when (mutants/src/run.rs, main.rs, prove.rs): the driver's own tests
# `run::tests::*` pin the stage order (its function's killers, then the pass's killers and the
# tests the diff adds or edits, then the rest in chunks of doubling CPU cost, monoliths last) and a
# capped target's sample; `defer_*` that a survivor, on a sample or not, defers its function's later
# mutants (listed in deferred.txt, failing the pass, no key `--iterate` skips) and `--no-defer`
# judges them; `branch::tests::*` which tests a changed path names; `prove::tests::*` that
# `--only-test` runs on the kept build until a source it compiled changes and runs a named test only
# under the mutants its kept recording reaches; `sources::tests::*` the one definition of a build's
# sources the kept build and the kept recordings share; `compile::tests::*` a target's candidate
# sample; `suite::tests::long_tests*` the record phase's order; `a_synced_tree*` that the kept tree
# rewrites only what changed. Then `mutants-owed` over a stub pass with a survivor on a sample and a
# deferred sibling lists both, marked.
#
# The memory cap (`WEIR_MUTANT_MEM`, a systemd user scope per test process): the driver's own tests
# `cap_*` (mutants/src/main.rs) run a stub test binary under a 64M cap. A mutant under which one
# test reads /dev/zero into memory is caught within seconds, by that test, "(killed at the memory
# cap)", and the pass's summary and exit status are a clean pass's (0); the same test growing
# unmutated fails the baseline naming the test and the variable; the driver's timeout still kills
# the test's process group inside its scope. With no `systemd-run` on `PATH` the cap is off, said
# on stderr, and nothing fails. A host with no user systemd skips the capped half, saying so.
#
# The refusal of a `TMPDIR` on tmpfs (docs/agent/rules.md 21; a second): the justfile's own recipes
# in a scratch directory (no git repository) whose `cargo` and driver are stubs. With a `TMPDIR` on a
# tmpfs mount, every recipe that reaches `weir-mutants` (`weir-mutants`, `land`, `deep`,
# `mutants-owed`, `mutants-diff`, `mutants`) exits 1 naming rule 21 and the fix, and does nothing
# else: no other output, no build, no landing tree. One on disk (the checkout's own `target/`) lets
# `weir-mutants` reach the driver with its arguments as given; an unset one is refused exactly when
# /tmp is tmpfs.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$here/target"
work=$(mktemp -d "$here/target/weir-mutants-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
fail() { echo "weir_mutants_test: $*" >&2; echo "--- output:" >&2; cat "$work/out" >&2; exit 1; }
[ "$(stat -f -c %T "$work")" != tmpfs ] || { echo "weir_mutants_test: the checkout's target/ is on tmpfs" >&2; exit 1; }
tmpfs=
while read -r _ mount type _; do
    if [ "$type" = tmpfs ] && [ -d "$mount" ] && [ -w "$mount" ] && [[ $mount != *\\* ]]; then tmpfs=$mount; break; fi
done </proc/mounts
[ -n "$tmpfs" ] || { echo "weir_mutants_test: no tmpfs mount on this host to refuse" >&2; exit 1; }

(cd "$here" && cargo test -q --locked --manifest-path mutants/Cargo.toml -- rerun_ >"$work/out" 2>&1) \
    || fail "the driver's rerun tests fail"
grep -q '^test result: ok. 2 passed' "$work/out" || fail "the driver's rerun tests did not both run"
for t in run::tests:: defer_ branch::tests:: prove::tests:: sources::tests:: compile::tests:: suite::tests::long_tests a_synced_tree; do
    (cd "$here" && cargo test -q --locked --manifest-path mutants/Cargo.toml -- "$t" >"$work/out" 2>&1) \
        || fail "the driver's $t tests fail"
    grep -qE '^test result: ok. [1-9][0-9]* passed' "$work/out" || fail "the driver ran no $t test"
done

if systemd-run --user --scope -q -p MemoryMax=64M -- true 2>/dev/null; then
    (cd "$here" && cargo test -q --locked --manifest-path mutants/Cargo.toml -- cap_ --nocapture >"$work/out" 2>&1) \
        || fail "the driver's memory cap tests fail"
    grep -q '^test result: ok. 4 passed; 0 failed; 1 ignored' "$work/out" || fail "the driver's memory cap tests did not all run"
    grep -qE '\[1/1\] caught m \(schema, 2 tests, [0-9.]+s\) by t::grows \(killed at the memory cap\)$' "$work/out" \
        || fail "the growing mutant is not listed caught by its test at the cap"
    grep -qF 't::grows: killed at the memory cap unmutated (WEIR_MUTANT_MEM=64M): raise WEIR_MUTANT_MEM or set it to off' "$work/out" \
        || fail "a baseline over the cap does not name the test and the variable"
else
    echo "weir_mutants_test: no user systemd here; the memory cap's capped tests skipped" >&2
fi
# `--color never`: under CARGO_TERM_COLOR=always (CI) escapes wrap the status word the sed anchors on.
exe=$(cd "$here" && cargo test --no-run --color never --locked --manifest-path mutants/Cargo.toml 2>&1 | sed -n 's/^ *Executable unittests src\/main.rs (\(.*\))$/\1/p')
[ -n "$exe" ] || fail "cargo names no test executable of the driver"
mkdir -p "$work/empty"
(cd "$here" && env PATH="$work/empty" "$exe" --exact tests::cap_absent_without_systemd --ignored --nocapture >"$work/out" 2>&1) \
    || fail "with no systemd-run on PATH the cap is not off"
grep -qF 'no user systemd enforces a memory cap here' "$work/out" || fail "with no systemd-run on PATH the driver does not say the cap is off"

mkdir -p "$work/bin" "$work/tmp" "$work/repo/mutants/target/release"
printf '#!/bin/sh\necho build >>"%s/built"\n' "$work" >"$work/bin/cargo"
# The driver stub prints its arguments; with STUB_PASS=caught|twice it writes the mutants.out of a
# pass whose mutant `a` timed out and was rerun (caught, or timed out again).
cat >"$work/repo/mutants/target/release/weir-mutants" <<'EOF'
#!/bin/sh
for a in "$@"; do echo "arg:$a"; done
[ -n "${STUB_PASS:-}" ] || exit 0
mkdir -p mutants.out
echo b >mutants.out/caught.txt; : >mutants.out/missed.txt; echo a >mutants.out/rerun.txt; echo '{}' >mutants.out/outcomes.json
if [ "$STUB_PASS" = defer ]; then
    : >mutants.out/rerun.txt; : >mutants.out/timeout.txt
    echo f1 >mutants.out/missed.txt; echo f1 >mutants.out/sampled.txt; echo f2 >mutants.out/deferred.txt
    echo "weir-mutants: 3 mutants in 0s: 1 missed (1 on a sample), 1 caught, 0 unviable, 0 timeouts, 1 deferred"
    exit 2
fi
if [ "$STUB_PASS" = caught ]; then
    echo a >>mutants.out/caught.txt; : >mutants.out/timeout.txt
    echo "weir-mutants: 2 mutants in 0s: 0 missed, 2 caught, 0 unviable, 0 timeouts (1 timeouts rerun 2 at once, 1 of them caught)"
    exit 0
fi
echo a >mutants.out/timeout.txt
echo "weir-mutants: 2 mutants in 0s: 0 missed, 1 caught, 0 unviable, 1 timeouts (1 timeouts rerun 2 at once, 0 of them caught)"
exit 3
EOF
chmod +x "$work/bin/cargo" "$work/repo/mutants/target/release/weir-mutants"
cp "$here/justfile" "$work/repo/justfile"
cd "$work/repo"
export PATH="$work/bin:$PATH"
# run TMPDIR=<dir>|unset <recipe> <args…>: its exit code; its output in $work/out.
run() {
    local c=0 e=("$1"); [ "$1" != unset ] || e=(-u TMPDIR)
    env "${e[@]}" just "${@:2}" >"$work/out" 2>&1 || c=$?; echo "$c"
}
refused() {
    [ "$1" = 1 ] || fail "$2: exit $1, expected 1"
    grep -qF 'docs/agent/rules.md 21' "$work/out" && grep -qF 'TMPDIR=/var/tmp/<round>/<name>' "$work/out" \
        || fail "$2: the refusal names neither rule 21 nor the fix"
    ! grep -vE '^TMPDIR .* is on tmpfs|^error: recipe `_tmpdir-on-disk` failed' "$work/out" >/dev/null \
        || fail "$2: something ran before the refusal"
    [ ! -e "$work/built" ] || fail "$2: built before refusing"
    [ ! -e "$work/repo-landing" ] || fail "$2: made the landing tree before refusing"
}

refused "$(run TMPDIR="$tmpfs" weir-mutants --since x --re 'a b')" "weir-mutants, TMPDIR=$tmpfs"
refused "$(run TMPDIR="$tmpfs" land x)" "land, TMPDIR=$tmpfs"
refused "$(run TMPDIR="$tmpfs" deep x)" "deep, TMPDIR=$tmpfs"
refused "$(run TMPDIR="$tmpfs" mutants-owed x)" "mutants-owed, TMPDIR=$tmpfs"
refused "$(run TMPDIR="$tmpfs" mutants-diff x)" "mutants-diff, TMPDIR=$tmpfs"
refused "$(run TMPDIR="$tmpfs" mutants)" "mutants, TMPDIR=$tmpfs"
c=$(run TMPDIR="$work/tmp" weir-mutants --since x --re 'a b')
[ "$c" = 0 ] || fail "TMPDIR on disk: exit $c"
[ "$(grep '^arg:' "$work/out")" = $'arg:--since\narg:x\narg:--re\narg:a b' ] || fail "TMPDIR on disk: the driver did not get its arguments as given"
[ -s "$work/built" ] || fail "TMPDIR on disk: the driver was not built"
rm "$work/built"
c=$(run unset weir-mutants --since x --re 'a b')
if [ "$(stat -f -c %T /tmp)" = tmpfs ]; then
    refused "$c" "TMPDIR unset, /tmp on tmpfs"
else
    [ "$c" = 0 ] || fail "TMPDIR unset, /tmp on disk: exit $c"
fi

# The rerun through `mutants-owed` and `mutants-diff`, over a git history whose one commit changes src/.
g() { git -C "$work/repo" -c user.name=t -c user.email=t@t "$@"; }
mkdir -p "$work/repo/src"; echo 'fn a() {}' >"$work/repo/src/a.rs"
g init -q; g add -A; g commit -qm base; base=$(g rev-parse HEAD)
echo 'fn b() {}' >>"$work/repo/src/a.rs"; g commit -qam change; head=$(g rev-parse HEAD)
c=$(STUB_PASS=caught run TMPDIR="$work/tmp" mutants-owed "$base" 8)
[ "$c" = 0 ] || fail "mutants-owed, rerun caught: exit $c, expected 0"
grep -qF '(1 timeouts rerun 2 at once, 1 of them caught)' "$work/out" && grep -qF 'mutants-owed: every mutant of' "$work/out" \
    || fail "mutants-owed, rerun caught: no rerun summary or no all-caught line"
[ "$(g rev-parse refs/weir/mutated)" = "$head" ] || fail "mutants-owed, rerun caught: refs/weir/mutated did not move"
[ "$(grep '^arg:' "$work/out" | head -2 | tr '\n' ' ')" = "arg:--since arg:$base " ] || fail "mutants-owed: the driver was not asked for the mutants since the base"
g update-ref -d refs/weir/mutated
c=$(STUB_PASS=twice run TMPDIR="$work/tmp" mutants-owed "$base" 8)
[ "$c" = 1 ] || fail "mutants-owed, timed out twice: exit $c, expected 1"
grep -qF '(1 timeouts rerun 2 at once, 0 of them caught)' "$work/out" || fail "mutants-owed, timed out twice: no rerun summary"
[ "$(cat "$work/repo/mutants.land/${base:0:8}-${head:0:8}.txt")" = "a  (rerun after a timeout)" ] \
    || fail "mutants-owed, timed out twice: the listing does not mark the rerun"
[ "$(g rev-parse refs/weir/mutated)" = "$head" ] || fail "mutants-owed, timed out twice: refs/weir/mutated did not move"
g update-ref -d refs/weir/mutated
c=$(STUB_PASS=defer run TMPDIR="$work/tmp" mutants-owed "$base" 8)
[ "$c" = 1 ] || fail "mutants-owed, deferred: exit $c, expected 1"
[ "$(cat "$work/repo/mutants.land/${base:0:8}-${head:0:8}.txt")" = $'f1  (missed on a sample)\nf2  (deferred behind a survivor of its function)' ] \
    || fail "mutants-owed, deferred: the listing does not mark the sample and the deferred mutant"
c=$(STUB_PASS=caught run TMPDIR="$work/tmp" mutants-diff "$base" 8)
[ "$c" = 0 ] && grep -qF '1 of them caught)' "$work/out" || fail "mutants-diff, rerun caught: exit $c or no rerun summary"
[ "$(grep '^arg:' "$work/out" | head -2 | tr '\n' ' ')" = "arg:--since arg:$base " ] || fail "mutants-diff: the driver was not asked for the mutants since the base"
c=$(STUB_PASS=twice run TMPDIR="$work/tmp" mutants-diff "$base" 8)
[ "$c" = 3 ] && grep -qF '0 of them caught)' "$work/out" || fail "mutants-diff, timed out twice: exit $c, expected 3, or no rerun summary"
echo "weir_mutants_test: ok"
