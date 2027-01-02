#!/usr/bin/env bash
# The landing gate's test (decision 7600): the justfile's own `land` recipe over a scratch
# repository whose cargo, harness lint, model-diff and route matrices are stubs, so it runs in
# seconds. A branch failing a case, the format, the blessing or a matrix it adds, a dirty
# checkout, a conflicting branch and a landing killed mid-gate each leave the checkout at its commit
# with a clean tree and a last line naming the failure; a checker change runs the loan, entry and
# product matrices with `WEIR` unset; a merge changing src/ runs no mutation pass and no fixed
# mutation set (`mutants-owed`, `mutate-set` and the driver are stubs that leave a marker) and
# leaves `refs/weir/mutated` where it was; a merge changing model/ runs `just model`, whose failure refuses the landing, and one
# changing nothing there does not; the proofs start before the build ends, in a copy of model/; a
# merge moving a std module runs `std_demand`, which any other leaves to the background; a merge
# changing model/, the checker or a matrix runs `just
# model-matrices-diff` (whole, or over the matrices it changes), whose failure refuses the landing,
# and a docs-only one does not; a merge changing playground/ runs the page's tests, whose
# failure refuses the landing, and another does not; a branch that moves while it is gated
# lands as it was and the last line names the move; a good branch lands as a merge commit and `land: ok`.
# The steps run at once (decisions 10610-10613): every test binary runs, from the landing tree with
# cargo's environment, though another failed first; a landing killed while the playground check and
# a test binary run stops both. The cpus (decision 12350): scripts/land_sched.py's replay of a real
# landing's binaries meets its bound. What passed is kept (decision 16345): a landing refused by one
# binary, mended in the file it alone reads, runs that one and keeps the others and model-diff,
# saying from which tree; the same failing merge landed again runs the one that failed; the next
# landing in a row keeps too; the merge that commits what the blessing moved keeps every binary; a
# src/ or tests/corpus/ change keeps nothing; and scripts/land_reads.py refuses a suite that reads
# a path its table does not list it for. Generated text joins the merge (scripts/land_generated.py):
# a merge whose counts or case list are stale lands with them computed, and so does one that
# conflicts in them alone, while a conflict in their hand-written part, or an interface item no
# merged commit has, refuses.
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
# r15753's landing 11 on 32 cpus: native took a quarter of what it had on record, and `examples` ran
# on alone for 850 s on the 4 cpus its share gave it (decision 16347).
python3 "$here/scripts/land_sched.py" replay <<'EOF' || { echo "land_test: a cost recorded four times too high idles the cpus" >&2; exit 1; }
native 41406 100 9370
examples 3825 58
std 2725 61
mats 2494 5
metamorphic 1936 24
roundtrip 654
lib 506
selfhost 411
explain 308
cli 307
fixes 295
surface 267
corpus 176
trace 147
lsp 144
rust_oracle 119
fmt 101
generate 90
EOF
# The eighth landing of r16610 (156 minutes on 14 cpus beside ten streams), its 46-minute case in groups
# (decision 17067): the short suites first, and still within the bound.
python3 "$here/scripts/land_sched.py" replay <<'EOF' || { echo "land_test: the short suites first miss the bound" >&2; exit 1; }
t:native 12965 801.4
mmd 9682 0.8
t:selfhost_programs 7600 700
t:std 3408 306.2
t:cases 2233
t:examples 1802 111.4
t:roundtrip 1704 122.2
t:selfhost_tool 1645
t:metamorphic 1574 7.9
t:selfhost 1480 123.4
mats 1411 1.1
t:selfhost_elab 997 138.5
t:selfhost_check 865 367.1
t:lib 616
t:selfhost_native 559 147.3
t:selfhost_fmt 388 31.7
t:explain 329 3.1
t:fixes 294 1.5
t:surface 248 4.6
t:selfhost_wasm 198
t:corpus 178 7.1
t:trace 162 9.0
t:lsp 161
t:fmt 124 3.2
t:rust_oracle 118
t:generate 83 1.8
t:selfhost_run 36 1.4
t:cli 34
t:spec 4 1.4
EOF
# A suite that runs whole at this landing is planned by what it spent when it last did, and each of
# its two costs stays by itself (decision 17886).
costs=$(mktemp) && printf 't:a 100 7\nt:b 5 \n' >"$costs"
for turn in "whole 900" "sample 120" "whole 950" "sample 130"; do
    bash -c 'source "$1/land_dispatch.sh"; costs_read "$2"; [ "$3" = sample ] || whole t:a; facts t:a; spent[t:a]=$4; costs_write "$2"' - "$here/scripts" "$costs" $turn
done >"$costs.said"
[ "$(tr '\n' ' ' <"$costs.said")" = "100 7 100 7 900 7 120 7 " ] && grep -q '^t:a+ 950 ' "$costs" && grep -q '^t:b 5 ' "$costs" ||
    { echo "land_test: a suite's two costs mix: $(cat "$costs.said" "$costs")" >&2; exit 1; }
rm -f "$costs" "$costs.said"
# Landing 10 of r16610: a suite that waited for its disk held 12 cpus for 43 minutes on one's work, and
# two more half of theirs, while native, four times its cost on record, ran on six (decision 17887).
python3 "$here/scripts/land_sched.py" replay <<'EOF' || { echo "land_test: cpus that a job leaves idle are not handed on" >&2; exit 1; }
t:native 6159 1188.8 22249
t:selfhost_programs 13152 885.1
t:std 4811 74.6
t:examples 4373 132.1
t:cases 2641
t:roundtrip 2471 152.8
t:selfhost_native 559 147 2429 2
t:selfhost_tool 1645 - 2177 0.9
t:selfhost_check 865 367 2061 1.4
mats 1985 1.7
t:metamorphic 1747 9.7
t:selfhost 1730 106.3
t:selfhost_elab 1254 89.4
t:std_demand 1091 26.2
t:lib 708
t:selfhost_fmt 499
t:explain 417
t:surface 384
t:lsp 180
t:cli 56
EOF
# It is taken from one that uses a cpu of its eight, and given to one that uses all of its own; not
# where no other could use them, nor before it was looked at; and `watch` tells the two apart.
state() { printf '%s\n' 'mask 12 2' "free$3" 'pending 0' "run t:a 900 - 0,1/2,3/4,5/6,7 8 100 $1" "run t:b 9000 50 8,9/10,11 4 100 $2" | python3 "$here/scripts/land_sched.py" plan | paste -sd' '; }
[ "$(state 1.0 4.0 "")" = "take t:a 2,3,4,5,6,7 grow t:b 2,3 grow t:b 4,5 grow t:b 6,7" ] && [ -z "$(state 1.0 1.9 "" | grep grow)" ] && [ -z "$(state - 4.0 "")" ] ||
    { echo "land_test: an idle job's cpus go wrong: $(state 1.0 4.0 ""); $(state 1.0 1.9 ""); $(state - 4.0 "")" >&2; exit 1; }
sleep 20 & idle=$!; bash -c 'for _ in 1 2; do timeout 20 sh -c "while :; do :; done" & done; wait' & busy=$!
saw=$(python3 "$here/scripts/land_sched.py" watch 4 "t:idle=$idle" "t:busy=$busy"); kill "$idle" $(pgrep -P "$busy") "$busy" 2>/dev/null
awk '$1 == "t:idle" { i = $3 } $1 == "t:busy" { b = $3; s = $2 } END { exit !(i < 0.5 && b > 1.5 && b < 3 && s >= 0) }' <<<"$saw" || { echo "land_test: what two jobs use is not seen: $saw" >&2; exit 1; }
# The dispatcher does it: of two jobs alike on record one sleeps, and the other, which has a thread a
# cpu, ends once it holds more than the half it began with.
if [ "$(nproc)" -ge 8 ]; then
    told=$(mktemp -d)
    WEIR_LAND_LOOK=2 bash -c 'source "$1/land_dispatch.sh"; logs=$2; mkdir "$logs/cpu"; stopped=""
        queue=(t:sleeps t:works); cost[t:sleeps]=9000 cost[t:works]=9000
        start() {
            case $1 in
                t:sleeps) launch "$1" "$2" / "$logs/a" sleep 60 ;;
                t:works) launch "$1" "$2" / "$logs/b" bash -c "n=\$(nproc); for i in \$(seq $widest); do timeout 60 sh -c \"while :; do :; done\" & done; for i in \$(seq 400); do [ \$(nproc) -le \$n ] || break; sleep 0.1; done; echo \$n \$(nproc); kill \$(jobs -p)" ;;
            esac
        }
        hand_out; reap; echo "$ended"; cat "$logs/b"; kill -- -"${pid_of[t:sleeps]}"' - "$here/scripts" "$told" >"$told/said" 2>/dev/null || true
    { read -r first; read -r before after; } <"$told/said" || true
    [ "$first" = t:works ] && [ "$after" -gt "$before" ] || { echo "land_test: a working job is not given a sleeping one's cpus: $(cat "$told/said")" >&2; exit 1; }
    rm -rf "$told"
fi
# A long suite waits for each short one to start, whatever order they were queued in.
plan=$(printf '%s\n' 'mask 8 2' 'free 0,1 2,3 4,5 6,7' 'pending 0' 'queue t:native 13000 800' 'queue t:lib 600 -' 'queue t:std 3000 300' 'queue t:lsp 160 -' | python3 "$here/scripts/land_sched.py" plan)
[ "$(cut -d' ' -f2 <<<"$plan" | head -2 | sort | tr '\n' ' ')" = "t:lib t:lsp " ] || { echo "land_test: a long suite starts before a short one: $plan" >&2; exit 1; }
# What a landing holds back (decision 17065), over plain data.
python3 - "$here/scripts" <<'EOF' || { echo "land_test: land_aside picks the wrong work" >&2; exit 1; }
import sys; sys.path.insert(0, sys.argv[1])
from land_aside import ASIDE, moves
trees = ["/r/weir", "/r/weir-a"]
proc = lambda **k: {"uid": 1, "parents": [9, 1], "cwd": "/home/u", "exe": "/usr/bin/x", "group": "0::/session"} | k
moved = lambda **k: moves(proc(**k), 7, trees, 1)
assert moved(cwd="/r/weir-a/tests") and moved(cwd="/var/tmp/s/d") and moved(exe="/r/weir-a/target/gate/weir")
assert not moved(cwd="/r/weir") and not moved(cwd="/r/weir-abc") and not moved(exe="/r/weir/target/release/weir")
assert not moved(cwd="/r/weir-a", parents=[9, 7, 1]) and not moved(cwd="/r/weir-a", uid=2)
assert not moved(cwd="/r/weir-a", group=f"0::/app.slice/{ASIDE}")
EOF
# On disk, under the checkout's target/: `land` refuses a `TMPDIR` on tmpfs (rule 21).
mkdir -p "$here/target"
work=$(mktemp -d "$here/target/land-test.XXXXXX")
mkdir "$work/tmp" && export TMPDIR="$work/tmp"
repo=$work/repo
trap 'git -C "$repo" worktree remove --force "$repo-landing" >/dev/null 2>&1; rm -rf "$work" "$repo-landing"' EXIT
fail() { echo "land_test: $*" >&2; echo "--- output:" >&2; cat "$work/out" >&2; tail -vn5 "$repo-landing"/target/land/*.log >&2; exit 1; }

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
        if [ -n "${WEIR_BLESS:-}" ]; then { grep -v '^\*\*' docs/corpus.md; find tests/corpus -name '*.w' | sort | sed 's/.*/**&** ✅/'; } >docs/corpus.md.new; mv docs/corpus.md.new docs/corpus.md; exit 0; fi
        case " $* " in
            *" --no-run "*) for b in "$LAND_TEST_BINS"/*; do printf '{"reason":"compiler-artifact","target":{"kind":["test"],"name":"%s"},"executable":"%s"}\n' "${b##*/}" "$b"; done; exit 0 ;;
            # Of selfhost/'s suites, which one names, there is none here.
            *" --test "*) exit 0 ;;
            *" --config "*)
                runner=$(sed -n "s/.*runner = \['\([^']*\)'\].*/\1/p" <<<"$*")
                for b in "$LAND_TEST_BINS"/*; do LAND_TEST_CARGO_ENV=1 "$runner" "$b" --quiet || exit 101; done; exit 0 ;;
        esac
        if grep -rqs SLOW tests; then echo $$ >"$LAND_TEST_SLOW"; sleep 60; fi
        if grep -rqs MOVEME tests; then b=$(git -C "$LAND_TEST_REPO" rev-parse moving); git -C "$LAND_TEST_REPO" update-ref refs/heads/moving "$(git -C "$LAND_TEST_REPO" commit-tree "$b^{tree}" -p "$b" -m later)"; fi
        ! grep -rqs BADCASE tests ;;
esac
EOF
# node: the page's tests, which fail on a playground/ file holding BADPLAY and wait on PLAYWAIT.
cat >"$work/bin/node" <<'EOF'
#!/usr/bin/env bash
echo "$*" >>"$LAND_TEST_PLAY"
if grep -rqs PLAYWAIT playground; then echo $$ >"$LAND_TEST_PLAYPID"; sleep 60; fi
! grep -rqs BADPLAY playground
EOF
printf '#!/bin/sh\necho "host: x86_64-land-test"\n' >"$work/bin/rustc"
# The test binaries, run as cargo runs them or failing: a does what the stub `cargo test` does
# and fails on BINFAIL; b, on BINDELAY, ends two seconds later than a or
# once it has every cpu, saying how many.
cat >"$work/bins/a" <<'EOF'
#!/usr/bin/env bash
echo "${0##*/}" >>"$LAND_TEST_RAN"
[ -n "${LAND_TEST_CARGO_ENV:-}" ] && [ -e justfile ] || { echo "not run as cargo runs it"; exit 1; }
if [ "${0##*/}" = a ]; then
    if grep -rqs SLOW tests; then setsid sleep 60 & echo $! >"$LAND_TEST_SLOW.apart"; echo $$ >"$LAND_TEST_SLOW"; sleep 60; fi
    if grep -rqs MOVEME tests; then b=$(git -C "$LAND_TEST_REPO" rev-parse moving); git -C "$LAND_TEST_REPO" update-ref refs/heads/moving "$(git -C "$LAND_TEST_REPO" commit-tree "$b^{tree}" -p "$b" -m later)"; fi
    ! grep -rqs BADCASE tests && ! grep -rqs BINFAIL tests || exit 101
else
    if grep -rqs LINGER tests; then echo $$ >"$LAND_TEST_SLOW"; sleep 60; fi
    if grep -rqs BINDELAY tests; then sleep 2; for _ in $(seq 300); do [ "$(nproc)" = "$WEIR_TEST_WIDEST" ] && break; sleep 0.1; done; echo "$(nproc) of $WEIR_TEST_WIDEST" >"$LAND_TEST_B_DONE"; fi
fi
EOF
cp "$work/bins/a" "$work/bins/b"
# A sweep left to the background but where a std module moves; it leaves what it was told.
printf '#!/bin/sh\necho "$WEIR_STD_DEMAND_SINCE" >>"$LAND_TEST_DEMAND"\n' >"$work/bins/std_demand"
chmod +x "$work/bin/cargo" "$work/bin/node" "$work/bin/rustc" "$work"/bins/*
# `WEIR` set here: the landing must run the matrices on its own build, so the stub fails if it sees it.
export PATH="$work/bin:$PATH" LAND_TEST_SLOW="$work/slow.pid" LAND_TEST_MATRICES="$work/matrices" LAND_TEST_MUTATION="$work/mutation" LAND_TEST_MODEL="$work/model" LAND_TEST_MMD="$work/mmd" LAND_TEST_PLAY="$work/play" LAND_TEST_REPO="$repo" WEIR=/nonexistent
# These landings hold back nobody's work.
export WEIR_LAND_ASIDE=no
export LAND_TEST_BINS="$work/bins" LAND_TEST_PLAYPID="$work/play.pid" LAND_TEST_B_DONE="$work/b.done" LAND_TEST_RAN="$work/ran" LAND_TEST_MDIFF="$work/mdiff" LAND_TEST_DEMAND="$work/demand"

cd "$repo"
git init -q -b master
git config user.email land@test && git config user.name land-test
mkdir -p scripts src/stdlib std selfhost wgrep tests/corpus/accept tests/cli tests/surface/accept docs
cp "$here/justfile" justfile
# The stubs override the real recipes; `matrices` records its arguments and fails on a matrix `hole`.
# A landing calls none of the mutation recipes: each leaves its name in $LAND_TEST_MUTATION.
cat >>justfile <<'EOF'

set allow-duplicate-recipes
model-diff:
    @echo run >>"$LAND_TEST_MDIFF"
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
model dir="model":
    #!/usr/bin/env bash
    echo "{{dir}} $([ -e target/land/5.log ] && echo late)" >>"$LAND_TEST_MODEL"
    ! grep -rqs BADPROOF {{dir}}
model-matrices-diff *names:
    #!/usr/bin/env bash
    echo "run:{{names}}" >>"$LAND_TEST_MMD"
    ! grep -rqs MMDSTALE model
EOF
echo 'raise SystemExit(0)' >scripts/harness.py
cat >scripts/guarantees.py <<'EOF'
import pathlib, re
n = len(list(pathlib.Path("tests/corpus/accept").glob("*.w")))
page = pathlib.Path("README.md")
page.write_text(re.sub("-->.*?<!--", f"-->{n}<!--", page.read_text()))
EOF
cp "$here"/scripts/land_{dispatch.sh,sched.py,reads.py,generated.py,aside.py} scripts/
printf '%s\n' /target >.gitignore
echo 'fn f() {}' >src/lib.rs
echo 'the blessing copies it' | tee selfhost/kept >wgrep/kept
mkdir -p std/net && echo m >std/net/m.weir
echo facts >src/stdlib/checked.txt
: >tests/cli/inline-hints.elab
echo '// a' >tests/a.rs; echo '// b' >tests/b.rs; echo '// demand' >tests/std_demand.rs
echo 'case a' >tests/corpus/accept/a.w
printf '# by hand\n**tests/corpus/accept/a.w** ✅\n' >docs/corpus.md
echo '<!-- n:accept -->1<!-- /n --> cases' >README.md
git add -A && git commit -qm base
# The last commit a mutation pass covered, as `mutants-owed` reads it.
git update-ref refs/weir/mutated HEAD
branch() { git checkout -q -b "$1" master; sh -c "$2"; git add -A; git commit -qm "$1"; git checkout -q master; }
branch bad-case 'echo BADCASE >>tests/corpus/accept/a.w'
branch bad-fmt 'echo BADFMT >>src/lib.rs'
branch stale-bless 'echo stale >tests/cli/inline-hints.elab'
branch conflict 'echo branch >docs/notes'
branch slow 'echo SLOW >>tests/corpus/accept/a.w'
branch good 'echo "fn h() {}" >>src/lib.rs'
branch bad-matrix 'mkdir -p tests/matrices/hole && echo pass >tests/matrices/hole/routes.py'
branch checker 'mkdir -p src/check && echo "fn k() {}" >src/check/k.rs'
branch bad-play 'mkdir -p playground && echo BADPLAY >playground/a.mjs'
branch docs-only 'echo guide >docs/guide; mkdir -p model && echo A-new.w >model/inside.txt'
branch bad-proof 'mkdir -p model && echo BADPROOF >model/P.lean'
branch proof 'mkdir -p model && echo "theorem t : True := trivial" >model/T.lean'
branch mmd-stale 'mkdir -p model && echo MMDSTALE >model/matrix-disagreements.txt'
branch moving 'echo MOVEME >>tests/corpus/accept/a.w'
branch concurrent 'echo BINFAIL >tests/a.rs; echo BINDELAY >tests/b.rs'
branch two 'mkdir -p playground && echo PLAYWAIT >playground/two.mjs; echo SLOW >tests/two.rs'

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
expect_refused bad-play 1 'FAILED: node --test playground/ (exit 1; log'
expect_refused stale-bless 1 'tests/cli/inline-hints.elab'
grep -q 'moved files' "$work/out" || fail "stale-bless: no line names the blessing"
git branch -q empty master
expect_refused empty 1 'nothing to land'
[ "$(grep -c '^land: ' "$work/out")" = 1 ] || fail "empty: a branch adding nothing was gated"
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
[ ! -e "$LAND_TEST_MMD" ] || fail "bad-proof: the landing ran on after its proofs failed"
c=$(land checker)
[ "$c" = 0 ] || fail "checker: exit $c"
[ "$(cat "$LAND_TEST_MATRICES")" = "depth handle-copy state-handle op-result op-result-field loan-lent loan-hunt loan-handle-field holder-write entry-identity entry-hunt entry-child entry-exit product" ] || fail "checker: matrices ran as \`$(cat "$LAND_TEST_MATRICES")\`"
[ ! -e "$LAND_TEST_MMD" ] || fail "checker: a merge changing src/check alone ran \`just model-matrices-diff\`, which is the background's"
rm -f "$LAND_TEST_MATRICES" "$LAND_TEST_MODEL"
expect_refused mmd-stale 1 'FAILED: just model-matrices-diff (exit 1; log'
rm -f "$LAND_TEST_MMD" "$LAND_TEST_MODEL"

# Killed mid-gate (SIGTERM to `just`): the step's process group dies, nothing reaches the checkout.
start=$(git rev-parse HEAD)
just land slow >"$work/out" 2>&1 &
jpid=$!
for _ in $(seq 600); do [ -s "$LAND_TEST_SLOW" ] && break; sleep 0.1; done
[ -s "$LAND_TEST_SLOW" ] || fail "slow: the gate's test step never started"
kill -TERM "$jpid"
wait "$jpid" && fail "slow: a killed landing exited 0" || true
grep -q 'land: interrupted; the checkout stays at' "$work/out" || fail "slow: no interruption report"
sleep 0.2
! kill -0 "$(cat "$LAND_TEST_SLOW")" 2>/dev/null || fail "slow: the killed step still runs"
! kill -0 "$(cat "$LAND_TEST_SLOW.apart")" 2>/dev/null || fail "slow: what the killed step ran in a group of its own still runs, and holds the lock"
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
[ ! -e "$LAND_TEST_PLAY" ] || fail "good: a merge changing nothing under playground/ ran the page's tests"
c=$(land docs-only)
[ "$c" = 0 ] && [ "$(tail -n1 "$work/out")" = "land: ok" ] || fail "docs-only: exit $c"
[ ! -e "$LAND_TEST_PLAY" ] || fail "docs-only: a merge changing nothing under playground/ ran the page's tests"
[ ! -e "$LAND_TEST_MODEL" ] || fail "docs-only: a merge changing nothing under model/ but its pin ran \`just model\`"
[ ! -e "$LAND_TEST_MMD" ] || fail "docs-only: a merge changing no model, checker or matrix ran \`just model-matrices-diff\`"
c=$(land proof)
[ "$c" = 0 ] && [ "$(tail -n1 "$work/out")" = "land: ok" ] || fail "proof: exit $c"
[ "$(cat "$LAND_TEST_MODEL")" = "target/proofs/model " ] || fail "proof: a merge changing model/ was to run \`just model\` once, over a copy, before the build ended: \`$(cat "$LAND_TEST_MODEL" 2>/dev/null)\`"
[ -e "$repo-landing/target/proofs/model/T.lean" ] || fail "proof: the copy proved is not the merge's model/"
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
[ "$(<"$LAND_TEST_B_DONE")" = "$(nproc) of $(nproc)" ] || fail "concurrent: b, running alone, held $(<"$LAND_TEST_B_DONE") cpus"
grep '^land: ' "$work/out" | tail -n1 | grep -q 'failed: [^ ]*/a\.log' || fail "concurrent: the last line does not name a's log"
# Killed while the playground check and a test binary run: both stop, and nothing reaches the
# checkout.
rm -f "$LAND_TEST_SLOW"
start=$(git rev-parse HEAD)
just land two >"$work/out" 2>&1 &
jpid=$!
for _ in $(seq 600); do [ -s "$LAND_TEST_PLAYPID" ] && [ -s "$LAND_TEST_SLOW" ] && break; sleep 0.1; done
[ -s "$LAND_TEST_PLAYPID" ] && [ -s "$LAND_TEST_SLOW" ] || fail "two: the playground check and the test binary never ran at once"
kill -TERM "$jpid"
wait "$jpid" && fail "two: a killed landing exited 0" || true
grep -q 'land: interrupted; the checkout stays at' "$work/out" || fail "two: no interruption report"
for f in "$LAND_TEST_PLAYPID" "$LAND_TEST_SLOW"; do ! kill -0 "$(cat "$f")" 2>/dev/null || fail "two: the killed step of $f still runs"; done
[ "$(git rev-parse HEAD)" = "$start" ] && [ -z "$(git status --porcelain)" ] || fail "two: the checkout moved or is not clean"

# Kept verdicts (decision 16345). `ran` empties the list of the binaries run and prints it.
ran() { sort "$LAND_TEST_RAN" 2>/dev/null | tr '\n' ' '; rm -f "$LAND_TEST_RAN"; }
kept() { sed -n "s/^land: $1 kept from \([0-9a-f]*\)\$/\1/p" "$work/out"; }
rm -f "$LAND_TEST_RAN" "$LAND_TEST_MDIFF"
branch src-moves 'echo "fn m() {}" >>src/lib.rs'
c=$(land src-moves)
[ "$c" = 0 ] && [ "$(ran)" = "a b " ] || fail "src-moves: exit $c, or a merge changing src/ did not run every binary"
! grep -q 'kept from' "$work/out" || fail "src-moves: a merge changing src/ kept a verdict"
[ -s "$LAND_TEST_MDIFF" ] || fail "src-moves: model-diff did not run"
rm -f "$LAND_TEST_MDIFF"
# `std_demand` runs over the std modules a merge moves, and only then (decision 16407).
[ ! -e "$LAND_TEST_DEMAND" ] || fail "a merge moving no std module ran std_demand"
start=$(git rev-parse HEAD)
branch std-moves 'echo "m, moved" >std/net/m.weir'
c=$(land std-moves)
[ "$c" = 0 ] && [ "$(ran)" = "a b " ] && [ "$(cat "$LAND_TEST_DEMAND" 2>/dev/null)" = "$start" ] || fail "std-moves: exit $c, or a merge moving a std module did not run std_demand since $start"
rm -f "$LAND_TEST_MDIFF"
branch half 'echo BINFAIL >tests/a.rs; echo "// b, moved" >tests/b.rs'
expect_refused half 1 'failed: '
[ "$(ran)" = "a b " ] || fail "half: a changed binary did not run"
[ ! -e "$LAND_TEST_MDIFF" ] && [ "$(kept 'MODEL_DIFF_PIN=1 just model-diff')" = "$(git rev-parse --short=12 'HEAD^{tree}')" ] || fail "half: model-diff was not kept from the last landing's tree"
gated=$(git -C "$repo-landing" rev-parse --short=12 'HEAD^{tree}')
made=$(stat -c %y "$repo-landing/tests/b.rs")
expect_refused half 1 'failed: '
[ "$(ran)" = "a " ] || fail "half again: the binary that failed, and it alone, was to run"
[ "$(kept b)" = "$gated" ] || fail "half again: b is not kept from $gated"
[ -n "$(kept 'the blessing (just rebless)')" ] || fail "half again: the blessing, which passed, ran again"
[ "$(stat -c %y "$repo-landing/tests/b.rs")" = "$made" ] || fail "half again: the landing wrote a file again that had not changed, so cargo builds it again"
git checkout -q half && echo '// a, mended' >tests/a.rs && git commit -qam mend && git checkout -q master
c=$(land half)
[ "$c" = 0 ] && [ "$(tail -n1 "$work/out")" = "land: ok" ] || fail "half mended: exit $c"
[ "$(ran)" = "a " ] && [ "$(kept b)" = "$gated" ] || fail "half mended: b, which reads nothing of the mend, was to be kept from $gated and a run"
# A failure ends a long suite in the middle and says so; the short one, which was running, ran on.
# What passed is kept: the mended branch runs what failed and what was stopped, nothing else.
costs=$repo/.git/weir-land-costs
branch long 'echo BINFAIL >tests/a.rs; echo LINGER >tests/b.rs'
{ grep -v '^t:b ' "$costs"; echo 't:b 9000 '; } >"$work/costs" && cp "$work/costs" "$costs"
rm -f "$LAND_TEST_SLOW"
from=$SECONDS
expect_refused long 1 'failed: '
[ $((SECONDS - from)) -lt 40 ] || fail "long: a failure waited for a long suite ($((SECONDS - from)) s)"
grep -q '^land: stopped at a failure; not run to their end: b *$' "$work/out" || fail "long: no line says b was stopped"
[ ! -s "$LAND_TEST_SLOW" ] || ! kill -0 "$(cat "$LAND_TEST_SLOW")" 2>/dev/null || fail "long: b still runs"
grep -q '^t:b 9000' "$costs" || fail "long: a suite stopped in the middle left its cost"
ran >/dev/null
git checkout -q long && echo '// a, long' >tests/a.rs && echo '// b, long' >tests/b.rs && git commit -qam mend && git checkout -q master
c=$(land long)
[ "$c" = 0 ] && [ "$(ran)" = "a b " ] || fail "long mended: exit $c, or not the two run"
branch next 'echo "// b, again" >tests/b.rs'
c=$(land next)
[ "$c" = 0 ] && [ "$(ran)" = "b " ] && [ -n "$(kept a)" ] || fail "next: the landing after one kept did not keep a and run b (exit $c)"
branch corpus 'echo "case c" >tests/corpus/accept/c.w; echo stale >tests/cli/inline-hints.elab'
expect_refused corpus 1 'tests/cli/inline-hints.elab'
[ -z "$(ran)" ] || fail "corpus: the suites ran though the blessing had moved a file"
git checkout -q corpus && : >tests/cli/inline-hints.elab && git commit -qam rebless && git checkout -q master
c=$(land corpus)
[ "$c" = 0 ] && [ "$(ran)" = "a b " ] || fail "corpus blessed: a merge changing the corpus kept a binary (exit $c)"
[ -n "$(kept 'MODEL_DIFF_PIN=1 just model-diff')" ] || fail "corpus blessed: model-diff ran again"
# Generated text joins the merge.
generated() { grep -qF "**tests/corpus/accept/$1.w** ✅" docs/corpus.md && grep -q -- "-->$2<!--" README.md && [ -z "$(git status --porcelain)" ] && [ "$(git log -1 --format=%P | wc -w)" = 2 ]; }
generated c 2 || fail "corpus: the merge does not hold its case list and its count"
new_case() { echo "echo 'case $1' >tests/corpus/accept/$1.w; echo '**tests/corpus/accept/$1.w** ✅' >>docs/corpus.md; echo '<!-- n:accept -->$2<!-- /n --> cases${3:-}' >README.md"; }
branch case-d "$(new_case d 3)"
branch case-e "$(new_case e 3); echo '<!-- n:accept -->4<!-- /n --> cases' >README.md"
branch case-f "$(new_case f 3 ', by hand')"
branch case-g "$(new_case g 3 ', by another hand')"
for b in d:3 e:4 f:5; do
    c=$(land "case-${b%:*}")
    [ "$c" = 0 ] && generated "${b%:*}" "${b#*:}" || fail "case-$b: a merge that differs from the last in generated text alone (exit $c)"
done
expect_refused case-g 1 'does not merge cleanly'
# An interface: an item as either merged commit has it is no news; a third text is.
iface=$work/iface && git init -q -b master "$iface" && mkdir "$iface/std"
items() { printf '# head\n\npub fn a%s() -> ()\n\npub fn b() -> ()\n%b' "$1" "$2" >"$iface/std/m.iface"; }
in_iface() { git -C "$iface" -c user.name=t -c user.email=t@t "$@" >/dev/null 2>&1; }
settled() { python3 "$here/scripts/land_generated.py" settle "$iface"; }
items '[Fs: Fs]' ''; in_iface add -A; in_iface commit -m base
in_iface checkout -b left; items '[Fs: Fs]' '  may diverge\n'; in_iface commit -am left
c='\npub fn c() -> ()\n'
in_iface checkout master; items '[Net: Net]' "$c"; in_iface commit -am right
! in_iface merge left || fail "iface: the two were to conflict"
python3 "$here/scripts/land_generated.py" resolve "$iface" >"$work/out" 2>&1 && in_iface commit -m merge || fail "iface: a conflict in an interface is not settled"
items '[Net: Net]' "  may diverge\n$c"
[ "$(settled)" = std/m.iface ] && in_iface commit --amend --no-edit || fail "iface: items as the merged commits have them were refused"
items '[Net: Net]' "  may panic\n$c"
[ -z "$(settled)" ] || fail "iface: an item neither merged commit has joined the merge"
printf '# head\n\npub fn b() -> ()\n  may diverge\n\npub fn c() -> ()\n' >"$iface/std/m.iface"
[ -z "$(settled)" ] || fail "iface: an item both merged commits have was dropped unseen"
in_iface checkout std; mkdir -p "$iface/tests/cli"; hints=$iface/tests/cli/inline-hints.elab
echo 'f(E__Clo__7_1)' >"$hints"; in_iface add -A; in_iface commit --amend --no-edit
echo 'f(E__Clo__9_1)' >"$hints"; [ "$(settled)" = tests/cli/inline-hints.elab ] || fail "hints: a closure's new number refuses"
echo 'g(E__Clo__9_1)' >"$hints"; [ -z "$(settled)" ] || fail "hints: a call that moved joined the merge"
# The table is every reader's: a suite that starts to read a path of it fails the check.
mkdir -p "$work/reads/tests/native"
printf 'fn f() { read("tests/std/a.weir") }\n' >"$work/reads/tests/new.rs"
python3 "$here/scripts/land_reads.py" check "$work/reads" >"$work/out" 2>&1 || fail "land_reads: a suite reading no path of the table is refused"
for reader in 'const S: &str = include_str!("native/a.w");' 'fn f() { read("tests/native/a.w") }' 'fn f() { list("tests/native") }' 'fn f() { repository_files(root) }'; do
    printf '%s\n' "$reader" >"$work/reads/tests/new.rs"; : >"$work/reads/tests/native/a.weir"
    ! python3 "$here/scripts/land_reads.py" check "$work/reads" >"$work/out" 2>&1 && grep -q 'tests/native/: tests/new.rs' "$work/out" || fail "land_reads: a new reader of tests/native is let by: $reader"
done
# Whose verdict a change leaves (decision 17066): one suite reads selfhost/run.known, a compiled-in
# document is every suite's, and one nobody has traced reads all.
python3 - "$here" <<'EOF' || fail "land_reads: a changed path is another suite's than it is"
import sys; sys.path.insert(0, sys.argv[1] + "/scripts")
from land_reads import embedded, reads_it
compiled = embedded(sys.argv[1])
again = lambda path, *names: [n for n in names if reads_it(n, path, compiled)]
some = "spec bless std corpus fmt selfhost_run mdiff mmd".split()
assert again("selfhost/run.known", *some) == ["spec", "selfhost_run"], again("selfhost/run.known", *some)
assert again("tests/cases/cli/a.case", *some, "cases") == ["spec", "cases"]
assert again("tests/std.rs", *some) == ["spec", "std"]
for path in "docs/core.md", "src/lib.rs", "std/buf.weir", "tests/common/mod.rs", "justfile", "Cargo.lock":
    assert again(path, *some) == some, path
assert reads_it("a_new_suite", "selfhost/run.known", compiled)
EOF
[ ! -e "$LAND_TEST_MUTATION" ] || fail "a landing ran $(tr '\n' ' ' <"$LAND_TEST_MUTATION")"
echo "land_test: ok"
