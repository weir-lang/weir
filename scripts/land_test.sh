#!/usr/bin/env bash
# The landing gate's test (decision 7600): the justfile's own `land` recipe over a scratch
# repository whose cargo, harness lint, model-diff and route matrices are stubs, so it runs in
# seconds. A branch failing a case, the format, the blessing or a matrix it adds, a dirty
# checkout, a conflicting branch and a landing killed mid-gate each leave the checkout at its commit
# with a clean tree and a last line naming the failure; a checker change runs the loan, entry and
# product matrices with `WEIR` unset; a merge changing src/ runs no mutation pass and no fixed
# mutation set (`mutants-owed`, `mutate-set` and the driver are stubs that leave a marker) and
# leaves `refs/weir/mutated` where it was; a merge changing model/ runs `just model`, whose failure refuses the landing, and one
# changing nothing there does not; a merge changing model/, the checker or a matrix runs `just
# model-matrices-diff` (whole, or over the matrices it changes), whose failure refuses the landing,
# and a docs-only one does not; a merge changing src/ checks the wasm playground crate, whose
# failure refuses the landing, and a docs-only one does not; a branch that moves while it is gated
# lands as it was and the last line names the move; a good branch lands as a merge commit and `land: ok`.
# The steps run at once (decisions 10610-10613): every test binary runs, from the landing tree with
# cargo's environment, though another failed first; a landing killed while the playground check and
# a test binary run stops both. The cpus (decision 12350): scripts/land_sched.py's replay of a real
# landing's binaries meets its bound.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
# The test binaries of r11904's first landing (spikes/r11904-mutants/logs/land-batch1-steps.log,
# 24 cpus): CPU-seconds, then the longest case where one is known (decisions 12230-12233, 12250).
python3 "$here/scripts/land_sched.py" replay <<'EOF' || { echo "land_test: the cpu hand-out misses its bound" >&2; exit 1; }
native 6485
incremental 3735 24
por 3331 326
lib 1919 33
std 1823 61
steer 1749 400
metamorphic 1381 24
examples 787 58
fmt_widths 454
explain 198
roundtrip 196
selfhost 191
surface 130
cli 112
corpus 106
trace 88
lsp 84
fixes 75
rust_oracle 71
generate 70
fmt 43
unicode 3
spec 2
bin-weir 1
copies 1
floats 1
rt_dev 1
EOF
# On disk, under the checkout's target/: `land` refuses a `TMPDIR` on tmpfs (rule 21).
mkdir -p "$here/target"
work=$(mktemp -d "$here/target/land-test.XXXXXX")
mkdir "$work/tmp" && export TMPDIR="$work/tmp"
repo=$work/repo
trap 'git -C "$repo" worktree remove --force "$repo-landing" >/dev/null 2>&1; rm -rf "$work" "$repo-landing"' EXIT
fail() { echo "land_test: $*" >&2; echo "--- output:" >&2; cat "$work/out" >&2; exit 1; }

# cargo: `build` makes a weir that blesses nothing; `fmt --check` fails on a src/ file holding
# BADFMT; `test` under WEIR_BLESS writes docs/corpus.md as the list of cases; `test --no-run`
# lists the stub test binaries a and b, and a `test` given a runner hands each to it, in cargo's
# environment (`LAND_TEST_CARGO_ENV`); any other `test` fails on a case holding BADCASE and, on one
# holding SLOW, records its pid and sleeps.
mkdir -p "$work/bin" "$work/bins" "$repo"
cat >"$work/bin/cargo" <<'EOF'
#!/usr/bin/env bash
case $1 in
    build) mkdir -p target/release && printf '#!/bin/sh\n' >target/release/weir && chmod +x target/release/weir ;;
    fmt) ! grep -rqs BADFMT src ;;
    test)
        if [ -n "${WEIR_BLESS:-}" ]; then find tests/corpus -name '*.w' | sort >docs/corpus.md; exit 0; fi
        case " $* " in
            *" --no-run "*) for b in "$LAND_TEST_BINS"/*; do printf '{"reason":"compiler-artifact","target":{"kind":["test"],"name":"%s"},"executable":"%s"}\n' "${b##*/}" "$b"; done; exit 0 ;;
            *" --config "*)
                runner=$(sed -n "s/.*runner = \['\([^']*\)'\].*/\1/p" <<<"$*")
                for b in "$LAND_TEST_BINS"/*; do LAND_TEST_CARGO_ENV=1 "$runner" "$b" --quiet || exit 101; done; exit 0 ;;
        esac
        if grep -rqs SLOW tests; then echo $$ >"$LAND_TEST_SLOW"; sleep 60; fi
        if grep -rqs MOVEME tests; then b=$(git -C "$LAND_TEST_REPO" rev-parse moving); git -C "$LAND_TEST_REPO" update-ref refs/heads/moving "$(git -C "$LAND_TEST_REPO" commit-tree "$b^{tree}" -p "$b" -m later)"; fi
        ! grep -rqs BADCASE tests ;;
    check) echo "$*" >>"$LAND_TEST_PLAY"; if grep -rqs PLAYWAIT src; then echo $$ >"$LAND_TEST_PLAYPID"; sleep 60; fi; ! grep -rqs BADPLAY src ;;
esac
EOF
printf '#!/bin/sh\necho "host: x86_64-land-test"\n' >"$work/bin/rustc"
# The test binaries, run as cargo runs them or failing: a does what the stub `cargo test` does
# and fails on BINFAIL; b, on BINDELAY, ends two seconds later than a, saying so.
cat >"$work/bins/a" <<'EOF'
#!/usr/bin/env bash
[ -n "${LAND_TEST_CARGO_ENV:-}" ] && [ -e justfile ] || { echo "not run as cargo runs it"; exit 1; }
if [ "${0##*/}" = a ]; then
    if grep -rqs SLOW tests; then echo $$ >"$LAND_TEST_SLOW"; sleep 60; fi
    if grep -rqs MOVEME tests; then b=$(git -C "$LAND_TEST_REPO" rev-parse moving); git -C "$LAND_TEST_REPO" update-ref refs/heads/moving "$(git -C "$LAND_TEST_REPO" commit-tree "$b^{tree}" -p "$b" -m later)"; fi
    ! grep -rqs BADCASE tests && ! grep -rqs BINFAIL tests || exit 101
else
    if grep -rqs BINDELAY tests; then sleep 2; touch "$LAND_TEST_B_DONE"; fi
fi
EOF
cp "$work/bins/a" "$work/bins/b"
chmod +x "$work/bin/cargo" "$work/bin/rustc" "$work/bins/a" "$work/bins/b"
# `WEIR` set here: the landing must run the matrices on its own build, so the stub fails if it sees it.
export PATH="$work/bin:$PATH" LAND_TEST_SLOW="$work/slow.pid" LAND_TEST_MATRICES="$work/matrices" LAND_TEST_MUTATION="$work/mutation" LAND_TEST_MODEL="$work/model" LAND_TEST_MMD="$work/mmd" LAND_TEST_PLAY="$work/play" LAND_TEST_REPO="$repo" WEIR=/nonexistent
export LAND_TEST_BINS="$work/bins" LAND_TEST_PLAYPID="$work/play.pid" LAND_TEST_B_DONE="$work/b.done"

cd "$repo"
git init -q -b master
git config user.email land@test && git config user.name land-test
mkdir -p scripts src tests/corpus/accept docs
cp "$here/justfile" justfile
# The stubs override the real recipes; `matrices` records its arguments and fails on a matrix `hole`.
# A landing calls none of the mutation recipes: each leaves its name in $LAND_TEST_MUTATION.
cat >>justfile <<'EOF'

set allow-duplicate-recipes
model-diff:
    @true
weir-mutants *args:
    @echo weir-mutants >>"$LAND_TEST_MUTATION"
mutants-owed *args:
    @echo mutants-owed >>"$LAND_TEST_MUTATION"
mutate-set *args:
    @echo mutate-set >>"$LAND_TEST_MUTATION"
matrices *args:
    #!/usr/bin/env bash
    echo "{{args}}" >>"$LAND_TEST_MATRICES"
    [ -z "${WEIR+x}" ] || { echo "matrices: WEIR is set"; exit 1; }
    case " {{args}} " in *" hole "*) exit 1 ;; esac
model:
    #!/usr/bin/env bash
    echo run >>"$LAND_TEST_MODEL"
    ! grep -rqs BADPROOF model
model-matrices-diff *names:
    #!/usr/bin/env bash
    echo "run:{{names}}" >>"$LAND_TEST_MMD"
    ! grep -rqs MMDSTALE model
EOF
echo 'raise SystemExit(0)' >scripts/harness.py
cp "$here/scripts/land_dispatch.sh" "$here/scripts/land_sched.py" scripts/
printf '%s\n' /target >.gitignore
echo 'fn f() {}' >src/lib.rs
echo 'case a' >tests/corpus/accept/a.w
echo tests/corpus/accept/a.w >docs/corpus.md
git add -A && git commit -qm base
# The last commit a mutation pass covered, as `mutants-owed` reads it.
git update-ref refs/weir/mutated HEAD
branch() { git checkout -q -b "$1" master; sh -c "$2"; git add -A; git commit -qm "$1"; git checkout -q master; }
branch bad-case 'echo BADCASE >>tests/corpus/accept/a.w'
branch bad-fmt 'echo BADFMT >>src/lib.rs'
branch stale-bless 'echo "case b" >tests/corpus/accept/b.w'
branch conflict 'echo branch >docs/notes'
branch slow 'echo SLOW >>tests/corpus/accept/a.w'
branch good 'echo "fn h() {}" >>src/lib.rs'
branch bad-matrix 'mkdir -p tests/matrices/hole && echo pass >tests/matrices/hole/routes.py'
branch checker 'mkdir -p src/check && echo "fn k() {}" >src/check/k.rs'
branch bad-play 'echo BADPLAY >>src/lib.rs'
branch docs-only 'echo guide >docs/guide'
branch bad-proof 'mkdir -p model && echo BADPROOF >model/P.lean'
branch proof 'mkdir -p model && echo "theorem t : True := trivial" >model/T.lean'
branch mmd-stale 'mkdir -p model && echo MMDSTALE >model/matrix-disagreements.txt'
branch moving 'echo MOVEME >>tests/corpus/accept/a.w'
branch concurrent 'echo BINFAIL >tests/fail.rs; echo BINDELAY >tests/delay.rs'
branch two 'echo PLAYWAIT >src/two.rs; echo SLOW >tests/two.rs'

land() { local c=0; just land "$1" >"$work/out" 2>&1 || c=$?; echo "$c"; }
# expect_refused <branch> <exit> <text the last line holds>
expect_refused() {
    local start c
    start=$(git rev-parse HEAD)
    c=$(land "$1")
    [ "$c" = "$2" ] || fail "$1: exit $c, expected $2"
    [ "$(git rev-parse HEAD)" = "$start" ] || fail "$1: the checkout moved"
    [ -z "$(git status --porcelain)" ] || fail "$1: the checkout is not clean"
    # The recipe's last line (`just` adds its own `error: recipe … failed` after it).
    grep '^land: ' "$work/out" | tail -n1 | grep -qF -- "$3" || fail "$1: the last line does not name \`$3\`"
}
expect_refused bad-case 1 'FAILED: cargo test --profile gate --no-fail-fast'
expect_refused bad-fmt 1 'FAILED: cargo fmt --check'
expect_refused bad-play 1 'FAILED: cargo check --release --manifest-path playground/Cargo.toml --target wasm32-unknown-unknown (exit 1; log'
expect_refused stale-bless 1 'docs/corpus.md'
grep -q 'moved files' "$work/out" || fail "stale-bless: no line names the blessing"
echo 'fn dirty() {}' >src/lib.rs
c=$(land good)
[ "$c" = 1 ] && grep -q 'uncommitted changes' "$work/out" || fail "a dirty checkout was not refused"
git checkout -q src/lib.rs
echo master >docs/notes && git add docs/notes && git commit -qm master-moves
expect_refused conflict 1 'does not merge cleanly'
expect_refused bad-matrix 1 'FAILED: just matrices hole'
rm -f "$LAND_TEST_MATRICES"
[ "$(cat "$LAND_TEST_MMD")" = "run:hole" ] || fail "bad-matrix: model-matrices-diff ran as \`$(cat "$LAND_TEST_MMD" 2>/dev/null)\`, not over the matrix it adds"
rm -f "$LAND_TEST_MMD"
expect_refused bad-proof 1 'FAILED: just model (exit 1; log'
[ -s "$LAND_TEST_MODEL" ] || fail "bad-proof: a merge changing model/ did not run \`just model\`"
rm -f "$LAND_TEST_MATRICES" "$LAND_TEST_MODEL"
[ "$(cat "$LAND_TEST_MMD")" = "run:" ] || fail "bad-proof: a merge changing model/ did not run \`just model-matrices-diff\` whole"
rm -f "$LAND_TEST_MMD"
c=$(land checker)
[ "$c" = 0 ] || fail "checker: exit $c"
[ "$(cat "$LAND_TEST_MATRICES")" = "depth handle-copy state-handle op-result op-result-field loan-lent loan-hunt loan-handle-field holder-write entry-identity entry-hunt entry-child entry-exit product" ] || fail "checker: matrices ran as \`$(cat "$LAND_TEST_MATRICES")\`"
[ "$(cat "$LAND_TEST_MMD")" = "run:" ] || fail "checker: a merge changing src/check did not run \`just model-matrices-diff\` whole"
rm -f "$LAND_TEST_MATRICES" "$LAND_TEST_MMD" "$LAND_TEST_MODEL"
expect_refused mmd-stale 1 'FAILED: just model-matrices-diff (exit 1; log'
rm -f "$LAND_TEST_MMD" "$LAND_TEST_MODEL"

# Killed mid-gate (SIGTERM to `just`): the step's process group dies, nothing reaches the checkout.
start=$(git rev-parse HEAD)
just land slow >"$work/out" 2>&1 &
jpid=$!
for _ in $(seq 100); do [ -s "$LAND_TEST_SLOW" ] && break; sleep 0.1; done
[ -s "$LAND_TEST_SLOW" ] || fail "slow: the gate's test step never started"
kill -TERM "$jpid"
wait "$jpid" && fail "slow: a killed landing exited 0" || true
grep -q 'land: interrupted; the checkout stays at' "$work/out" || fail "slow: no interruption report"
sleep 0.2
! kill -0 "$(cat "$LAND_TEST_SLOW")" 2>/dev/null || fail "slow: the killed step still runs"
[ "$(git rev-parse HEAD)" = "$start" ] && [ -z "$(git status --porcelain)" ] || fail "slow: the checkout moved or is not clean"

rm -f "$LAND_TEST_PLAY"
from=$(git rev-parse refs/weir/mutated)
c=$(land good)
[ "$c" = 0 ] || fail "good: exit $c"
grep -q 'landing of slow onto .* was interrupted before its merge reached the checkout' "$work/out" || fail "good: the interrupted landing is not reported"
[ "$(tail -n1 "$work/out")" = "land: ok" ] || fail "good: the last line is not \`land: ok\`"
[ "$(git rev-parse HEAD^1)" = "$start" ] && [ "$(git rev-parse HEAD^2)" = "$(git rev-parse good)" ] || fail "good: HEAD is not the merge of good onto $start"
[ "$(git log -1 --format=%s)" = "Merge branch 'good'" ] || fail "good: merge subject $(git log -1 --format=%s)"
[ -z "$(git status --porcelain)" ] || fail "good: the checkout is not clean"
[ ! -e "$LAND_TEST_MATRICES" ] || fail "good: a branch touching no checker or matrix ran \`just matrices $(cat "$LAND_TEST_MATRICES")\`"
[ ! -e "$LAND_TEST_MMD" ] || fail "good: a branch touching no model, checker or matrix ran \`just model-matrices-diff\`"
[ ! -e "$LAND_TEST_MUTATION" ] || fail "good: a merge changing src/ ran $(tr '\n' ' ' <"$LAND_TEST_MUTATION")"
[ "$(git rev-parse refs/weir/mutated)" = "$from" ] || fail "good: refs/weir/mutated moved"
[ "$(cat "$LAND_TEST_PLAY")" = "check -q --release --manifest-path playground/Cargo.toml --target wasm32-unknown-unknown" ] || fail "good: a merge changing src/ checked the playground as \`$(cat "$LAND_TEST_PLAY" 2>/dev/null)\`"
rm -f "$LAND_TEST_PLAY"
c=$(land docs-only)
[ "$c" = 0 ] && [ "$(tail -n1 "$work/out")" = "land: ok" ] || fail "docs-only: exit $c"
[ ! -e "$LAND_TEST_PLAY" ] || fail "docs-only: a merge changing no src/, std/, Cargo file or playground/ checked the playground"
[ ! -e "$LAND_TEST_MODEL" ] || fail "docs-only: a merge changing nothing under model/ ran \`just model\`"
[ ! -e "$LAND_TEST_MMD" ] || fail "docs-only: a merge changing no model, checker or matrix ran \`just model-matrices-diff\`"
c=$(land proof)
[ "$c" = 0 ] && [ "$(tail -n1 "$work/out")" = "land: ok" ] || fail "proof: exit $c"
[ -s "$LAND_TEST_MODEL" ] || fail "proof: a merge changing model/ did not run \`just model\`"
[ "$(cat "$LAND_TEST_MMD")" = "run:" ] || fail "proof: a merge changing model/ did not run \`just model-matrices-diff\` whole"
# A commit made on the branch while it is gated stays out of the merge, and the landing says so.
gated=$(git rev-parse moving) start=$(git rev-parse HEAD)
c=$(land moving)
[ "$c" = 1 ] || fail "moving: exit $c, expected 1"
[ "$(git rev-parse HEAD^1)" = "$start" ] && [ "$(git rev-parse HEAD^2)" = "$gated" ] || fail "moving: HEAD is not the merge of the tip gating began from"
[ "$(git rev-parse moving)" != "$gated" ] && git merge-base --is-ancestor "$gated" moving || fail "moving: the stub did not move the branch"
grep '^land: ' "$work/out" | tail -n1 | grep -qF "moved to $(git rev-parse --short=8 moving) meanwhile; land it again" || fail "moving: the last line does not name the move"

# The steps at once (decisions 10610-10613). A test binary failing while another runs: the other
# runs to its end, and the last line names the log of the one that failed.
expect_refused concurrent 1 'FAILED: cargo test --profile gate --no-fail-fast (exit 101; log'
[ -e "$LAND_TEST_B_DONE" ] || fail "concurrent: b did not run to its end once a had failed"
grep '^land: ' "$work/out" | tail -n1 | grep -q 'failed: [^ ]*/a\.log' || fail "concurrent: the last line does not name a's log"
# Killed while the playground check and a test binary run: both stop, and nothing reaches the
# checkout.
rm -f "$LAND_TEST_SLOW"
start=$(git rev-parse HEAD)
just land two >"$work/out" 2>&1 &
jpid=$!
for _ in $(seq 100); do [ -s "$LAND_TEST_PLAYPID" ] && [ -s "$LAND_TEST_SLOW" ] && break; sleep 0.1; done
[ -s "$LAND_TEST_PLAYPID" ] && [ -s "$LAND_TEST_SLOW" ] || fail "two: the playground check and the test binary never ran at once"
kill -TERM "$jpid"
wait "$jpid" && fail "two: a killed landing exited 0" || true
grep -q 'land: interrupted; the checkout stays at' "$work/out" || fail "two: no interruption report"
for f in "$LAND_TEST_PLAYPID" "$LAND_TEST_SLOW"; do ! kill -0 "$(cat "$f")" 2>/dev/null || fail "two: the killed step of $f still runs"; done
[ "$(git rev-parse HEAD)" = "$start" ] && [ -z "$(git status --porcelain)" ] || fail "two: the checkout moved or is not clean"
[ ! -e "$LAND_TEST_MUTATION" ] || fail "a landing ran $(tr '\n' ' ' <"$LAND_TEST_MUTATION")"
echo "land_test: ok"
