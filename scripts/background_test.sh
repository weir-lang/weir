#!/usr/bin/env bash
# `just background`'s test (seconds): the justfile's own `background` and `background-report` over
# a scratch repository whose `check`, sweeps, fuzzers, differentials and mutation driver are stubs
# (the real `_deep-steps` and `mutants-owed` run). With `refs/weir/mutated` unset, or another run
# holding its lock, it exits 1 and writes no report. A run started from a checkout on another
# branch, with staged, unstaged and untracked changes, runs every step in `<repo>-background` at
# master's commit at nice 19 with `TMPDIR` under that tree's target/ (the caller's unset), though
# `check` failed; it exits 0 with a surviving mutant and a fuzzer finding, its report naming the
# survivor, the finding with its replay and each file the self-hosted front end drifted on,
# `last.md` linking to it and `background-report` printing it; it moves `refs/weir/mutated` to
# master; and the checkout's HEAD, index and files are as they were. A run whose driver stops
# before judging (a stale exclusion) leaves the ref and reports its mutants not judged, with the
# driver's reason, never "none.".
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$here/target"
work=$(mktemp -d "$here/target/background-test.XXXXXX")
repo=$work/repo
trap 'git -C "$repo" worktree remove --force "$repo-background" >/dev/null 2>&1; rm -rf "$work" "$repo-background"' EXIT
touch "$work/out"
fail() { echo "background_test: $*" >&2; echo "--- output:" >&2; cat "$work/out" >&2; exit 1; }

mkdir -p "$work/bin" "$repo"
# cargo: the native differential's step and the self-hosted front end's, which finds two files
# drifted; records where and how each ran.
cat >"$work/bin/cargo" <<'EOF'
#!/bin/sh
echo "cargo $(pwd) $*" >>"$BG_TEST_RAN"
case " $* " in *" --test selfhost "*)
    echo "DRIFT tests/corpus/accept/a.w: exit Some(1) for 0"
    echo "DRIFT examples/b.weir (elaborated): line 3"
    exit 101 ;;
esac
EOF
chmod +x "$work/bin/cargo"
export PATH="$work/bin:$PATH" BG_TEST_RAN="$work/ran"

cd "$repo"
git init -q -b master
git config user.email bg@test && git config user.name bg-test
mkdir -p scripts src
cp "$here/justfile" justfile
# The stubs override the real recipes, each recording its name and directory: `check` also its
# niceness and `TMPDIR`, and fails; `mutate` reports a finding; the driver a survivor (exit 2).
cat >>justfile <<'EOF'

set allow-duplicate-recipes
check:
    #!/usr/bin/env bash
    echo "check $(pwd) nice=$(nice) tmp=$TMPDIR" >>"$BG_TEST_RAN"
    echo "check: FAILED"; exit 1
mutate secs="30":
    #!/usr/bin/env bash
    echo "mutate $(pwd) seed=$WEIR_MUT_SEED" >>"$BG_TEST_RAN"
    echo "FINDING race on a: mutant 42 by swap (1 like it) -> target/mutate-failures/a-42.w"; exit 1
weir-mutants *args:
    #!/usr/bin/env bash
    echo "weir-mutants $(pwd) {{args}}" >>"$BG_TEST_RAN"
    rm -rf mutants.out && mkdir mutants.out && echo '{}' >mutants.out/outcomes.json
    : >mutants.out/rerun.txt; : >mutants.out/timeout.txt
    echo "src/lib.rs:1:1: replace f with ()" >mutants.out/missed.txt
    if [ -n "${BG_TEST_STALE:-}" ]; then
        echo "weir-mutants: mutants/exclude.toml: 1 entries that match no mutant of this tree."
        echo '  entry 7: what = "^replace f$"'
        exit 1
    fi
    exit 2
self-fuzz secs="3600" *flags:
    @echo "self-fuzz $(pwd)" >>"$BG_TEST_RAN"
    @echo "// 7: raw, from R-a by carry-local"; echo "carriers: 9, 2, 1"; exit 1
self-mutants jobs="" *flags:
    #!/usr/bin/env bash
    echo "self-mutants $(pwd)" >>"$BG_TEST_RAN"
    if [ -n "${BG_TEST_STALE:-}" ]; then echo "self-mutants: no weir of this tree"; exit 2; fi
    mkdir -p mutants.land
    echo "7 left out selfhost/check/a.weir:1:1 g R-Loan x.push(y)" >"mutants.land/self-$(git rev-parse --short=8 HEAD).txt"; exit 1
matrices *args:
    @echo "matrices $(pwd)" >>"$BG_TEST_RAN"
gen n="6000" start="0":
    @echo "gen $(pwd)" >>"$BG_TEST_RAN"
fuzz-smoke secs="60":
    @echo "fuzz-smoke $(pwd)" >>"$BG_TEST_RAN"
playground-smoke:
    @echo "playground-smoke $(pwd)" >>"$BG_TEST_RAN"
model-gen-diff n="100000" start="0":
    @echo "model-gen-diff $(pwd)" >>"$BG_TEST_RAN"
model-frag-diff n="20000" start="0":
    @echo "model-frag-diff $(pwd)" >>"$BG_TEST_RAN"
model-matrices-diff *names:
    @echo "model-matrices-diff $(pwd)" >>"$BG_TEST_RAN"
EOF
echo 'raise SystemExit(0)' >scripts/harness.py
printf '%s\n' /target /mutants.out /mutants.out.old /mutants.land >.gitignore
echo 'fn f() {}' >src/lib.rs
git add -A && git commit -qm base
base=$(git rev-parse HEAD)
dir=$repo/.git/weir-background
bg() { local c=0; just background "$@" >"$work/out" 2>&1 || c=$?; echo "$c"; }
noreport() { [ -z "$(find "$dir" -name '*.md' 2>/dev/null)" ] || fail "$1: a report was written"; }

c=0; just background-report >"$work/out" 2>&1 || c=$?
[ "$c" = 1 ] && grep -qF 'no run has ended' "$work/out" || fail "background-report before a run: exit $c"
c=$(bg)
[ "$c" != 0 ] && grep -qF 'refs/weir/mutated is unset' "$work/out" || fail "ref unset: exit $c"
noreport "ref unset"
[ ! -e "$BG_TEST_RAN" ] || fail "ref unset: a step ran"

git update-ref refs/weir/mutated "$base"
echo 'fn g() {}' >>src/lib.rs && git commit -qam master-moves
master=$(git rev-parse master) short=$(git rev-parse --short=9 master)
mkdir -p "$dir"
exec 8>"$dir/lock"
flock 8
c=$(bg)
[ "$c" != 0 ] && grep -qF 'another run holds' "$work/out" || fail "lock held: exit $c"
exec 8>&-
noreport "lock held"
[ ! -e "$BG_TEST_RAN" ] || fail "lock held: a step ran"
[ "$(git rev-parse refs/weir/mutated)" = "$base" ] || fail "lock held: the ref moved"

c=0; BG_TEST_STALE=1 just background >"$work/out" 2>&1 || c=$?
[ "$c" = 0 ] || fail "a run whose driver stopped: exit $c"
[ "$(git rev-parse refs/weir/mutated)" = "$base" ] || fail "a run whose driver stopped moved the ref"
grep -qF 'not judged: `mutants-owed` exited 1 before its pass ended' "$dir/$short.md" \
    && grep -qF '    weir-mutants: mutants/exclude.toml: 1 entries that match no mutant' "$dir/$short.md" \
    && grep -qF '      entry 7: what = "^replace f$"' "$dir/$short.md" \
    && ! grep -qxF 'none.' <(sed -n '/^## Mutation survivors/,/^## Findings/p' "$dir/$short.md") \
    || fail "a pass that stopped is not reported as not judged: $(sed -n '/^## Mutation/,/^## Findings/p' "$dir/$short.md")"
grep -qF 'not judged: `self-mutants` exited 2 before its pass ended' "$dir/$short.md" \
    && grep -qxF '    self-mutants: no weir of this tree' "$dir/$short.md" \
    || fail "a pass over the checker written in Weir that stopped is not reported as not judged"
: >"$BG_TEST_RAN"

# The checkout on a branch of its own, with staged, unstaged and untracked changes.
git checkout -q -b work
echo 'fn w() {}' >>src/lib.rs && git commit -qam work
echo staged >src/staged.rs && git add src/staged.rs
echo unstaged >>src/lib.rs
echo untracked >notes
state() { git rev-parse HEAD; git status --porcelain; git diff; git diff --cached; cat src/lib.rs src/staged.rs notes; }
before=$(state)
c=0; env -u TMPDIR just background >"$work/out" 2>&1 || c=$?
[ "$c" = 0 ] || fail "a run with findings: exit $c"
[ "$(state)" = "$before" ] || fail "the checkout's HEAD, index or files changed"
[ "$(git rev-parse refs/weir/mutated)" = "$master" ] || fail "the ref did not move to master after the pass"
for s in check matrices weir-mutants self-mutants self-fuzz gen mutate fuzz-smoke playground-smoke cargo model-gen-diff model-frag-diff model-matrices-diff; do
    grep -q "^$s $repo-background\( \|$\)" "$BG_TEST_RAN" || fail "step $s did not run in $repo-background: $(cat "$BG_TEST_RAN")"
done
grep -qF "check $repo-background nice=19 tmp=$repo-background-tmp" "$BG_TEST_RAN" || fail "check ran as: $(grep '^check' "$BG_TEST_RAN")"
grep -qF -- "weir-mutants $repo-background --since $base --no-defer" "$BG_TEST_RAN" || fail "the driver ran as: $(grep '^weir-mutants' "$BG_TEST_RAN")"
[ "$(git -C "$repo-background" rev-parse HEAD)" = "$master" ] || fail "the background tree is not at master"
report=$dir/$short.md
[ -s "$report" ] && [ "$(readlink "$dir/last.md")" = "$short.md" ] || fail "no report $report, or last.md does not link to it"
seed=$(sed -n 's/^- seed: \([0-9]*\) .*/\1/p' "$report")
[ -n "$seed" ] && grep -q "^mutate $repo-background seed=$seed$" "$BG_TEST_RAN" || fail "the report's seed is not the fuzzer's"
grep -qxF -- "- src/lib.rs:1:1: replace f with ()" "$report" || fail "the survivor is not named"
grep -qxF -- "- 7 left out selfhost/check/a.weir:1:1 g R-Loan x.push(y)" "$report" || fail "the survivor of the checker written in Weir is not named"
! grep -qF -- "- self-mutants (exit" "$report" || fail "the pass's survivors are a finding too"
grep -qF -- "FINDING race on a: mutant 42 by swap (1 like it)" "$report" && grep -qF "replay: \`WEIR_MUT_SEED=$seed WEIR_MUT_REPLAY=42 just mutate 300\`" "$report" \
    && grep -qF "WEIR_MUT_REPLAY=42 just mutate-carriers\`" "$report" && grep -qxF "    // 7: raw, from R-a by carry-local" "$report" \
    || fail "the fuzzer finding or its replay is not named"
grep -qxF -- "- self-fuzz: carriers: 9, 2, 1" "$report" || fail "the carriers' line is not in the report"
grep -qF -- "- check (exit 1): replay: \`just check\`" "$report" || fail "the failed check is not listed"
for s in selfhost selfhost_tool; do
    grep -qxF "cargo $repo-background test -q --profile gate --test $s" "$BG_TEST_RAN" || fail "$s was not run"
done
grep -qF -- "- selfhost (exit 101): 2 files on which selfhost/ and the Rust implementation differ" "$report" \
    && grep -qxF "    tests/corpus/accept/a.w: exit Some(1) for 0" "$report" \
    && grep -qxF "    examples/b.weir (elaborated): line 3" "$report" \
    || fail "a drifted file is not named"
grep -qF "| check | 1 | " "$report" && grep -qF "| model-matrices-diff | 0 | " "$report" || fail "the steps' table lacks a step"
grep -qF -- "- \`refs/weir/mutated\`: moved to $short" "$report" || fail "the report does not say the ref moved"
just background-report >"$work/report" 2>&1 && cmp -s "$work/report" "$report" || fail "background-report does not print the report"
echo "background_test: ok"
