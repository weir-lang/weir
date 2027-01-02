#!/usr/bin/env bash
# scripts/landed.py's test (seconds), on a repository of its own with an origin: a branch that was merged, one
# whose tree a commit of master has, and a stream's that such a one merged, go with their worktrees, their
# notes kept aside and their tips under refs/weir/landed; one that has not landed, one with a changed file, one
# that is locked, in use or just touched, a recipe's tree and the checkout itself stay; on GitHub what landed and what is old
# goes, and what builds left that none will read: of Lean's cache what no worktree's build names, and the
# copies of a mutation pass whose process is gone. Without --clean nothing does.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
stays=
trap '[ -z "$stays" ] || kill "$stays" 2>/dev/null; rm -rf "$work"' EXIT
fail() { echo "landed_test: $*" >&2; [ ! -s "$work/out" ] || sed 's/^/  /' "$work/out" >&2; exit 1; }
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

git init -q --bare "$work/origin"
git init -q -b master "$work/weir"
cd "$work/weir"
git remote add origin "$work/origin"
printf 'target/\n' > .gitignore
git add -A && git commit -qm base

# A branch with a commit of its own, in a worktree of its name that holds a build.
branch() {
    git worktree add -q -b "$1" "$work/$1" "${2:-master}"
    echo "$1" > "$work/$1/$1.txt"
    git -C "$work/$1" add -A && git -C "$work/$1" commit -qm "$1"
    mkdir "$work/$1/target" && echo built > "$work/$1/target/weir"
}
for b in merged open changed locked used fresh; do branch $b; done
git branch -q alone merged
branch stream
# Two streams' work lands as one commit: its tree is that of the branch that has both.
branch whole stream
for b in merged changed locked used fresh; do git merge -q --no-ff -m "land $b" $b; done
git -C "$work/whole" merge -q -m "on master" master
git update-ref refs/heads/master "$(git commit-tree "$(git rev-parse "whole^{tree}")" -p master -m "stream and whole")"
git reset -q --hard
git branch -q gone-later whole~1

# A tree that a recipe keeps, on a commit that landed.
git worktree add -q --detach "$work/weir-background" merged

echo notes > "$work/merged/proposed-decisions-Merged.md"
echo more >> "$work/changed/changed.txt"
git worktree lock "$work/locked"
(cd "$work/used" && exec sleep 600) & stays=$!

git push -q origin master merged:gate/merged whole:bless/whole open:gate/open
GIT_COMMITTER_DATE='2020-01-01T00:00:00Z' git commit-tree "$(git rev-parse "open^{tree}")" -p open -m old > "$work/old"
git push -q origin "$(cat "$work/old"):refs/heads/gate/old" "$(cat "$work/old"):refs/heads/other/old"

# All were left alone for two days but one.
find .git/worktrees .git/logs -not -path '*fresh*' -exec touch -d '2 days ago' {} +

# A cache of Lean's: what a build here names, what was made lately, another project's, and the rest.
export HOME=$work/home
lean=$HOME/.elan/toolchains/lean/lake/cache
mkdir -p "$lean/outputs/kw" "$lean/outputs/other" "$lean/artifacts" model/.lake/build "$work/scratch/a/b"
answer() { echo "{\"data\": {\"o\": [\"$2.olean\"], \"m\": true}}" > "$lean/outputs/$1.json"; echo proof > "$lean/artifacts/$2.olean"; }
answer kw/used 1; answer kw/young 2; answer kw/spent 3; answer other/theirs 4; answer kw/shares 1
echo '{"depHash": "used"}' > model/.lake/build/M.trace
find "$lean" -type f -not -name young.json -not -name 2.olean -exec touch -d '9 days ago' {} +
: & gone=$!; wait $gone
mkdir "$work/scratch/a/b/weir-mutants-$gone" "$work/scratch/a/weir-mutants-$stays" "$work/scratch/weir-mutants-notes"

landed() { python3 "$here/scripts/landed.py" --scratch "$work/scratch" "$@" > "$work/out" 2>&1 || fail "$*: exit $?"; }
names() { git for-each-ref --format='%(refname:short)' "$1" | tr '\n' ' '; }
touch "$work/out"
before="$(names refs/heads) $(git -C "$work/origin" for-each-ref) $(find "$work" -not -path '*/.git/*' | sort)"
landed
grep -q "^worktree: $work/merged$" "$work/out" || fail "it does not say that merged would go"
grep -q "^stays: $work/changed: 1 files changed: changed.txt$" "$work/out" || fail "no reason for changed"
grep -q "^stays: $work/used: in use: sleep $stays$" "$work/out" || fail "no reason for used"
grep -q "^spent: 1 files and directories of stopped mutation passes" "$work/out" && grep -q "^spent: 3 files and directories of Lean's cache" "$work/out" \
    || fail "it does not say what is spent"
[ "$before" = "$(names refs/heads) $(git -C "$work/origin" for-each-ref) $(find "$work" -not -path '*/.git/*' | sort)" ] || fail "it removed something unasked"

tip=$(git rev-parse merged)
landed --clean
for b in merged stream whole; do [ ! -e "$work/$b" ] || fail "the worktree of $b is there"; done
for b in open changed locked used fresh; do [ -e "$work/$b/target/weir" ] || fail "the worktree of $b is gone"; done
[ "$(names refs/heads)" = "changed fresh locked master open used " ] || fail "branches left: $(names refs/heads)"
[ -e "$work/weir-background" ] || fail "the tree of \`just background\` is gone"
[ "$(git rev-parse "refs/weir/landed/merged/${tip:0:10}")" = "$tip" ] || fail "merged's tip is not kept"
[ "$(cat .git/weir-landed/merged/proposed-decisions-Merged.md)" = notes ] || fail "merged's notes are gone"
[ "$(git -C "$work/origin" for-each-ref --format='%(refname:lstrip=2)' | tr '\n' ' ')" = "gate/open master other/old " ] \
    || fail "on origin: $(git -C "$work/origin" for-each-ref)"
grep -qx "landed: 3 worktrees, 5 branches and 3 on GitHub removed, [0-9-]* GiB freed; 4 worktrees of landed commits stay, 1 touched lately" "$work/out" \
    || fail "the line it ends with"
[ "$(ls "$lean/outputs/kw" "$lean/artifacts" | grep json | tr '\n' ' ')" = "used.json young.json " ] || fail "answers of Lean's: $(ls "$lean/outputs/kw")"
[ "$(ls "$lean/artifacts" | tr '\n' ' ')" = "1.olean 2.olean 4.olean " ] || fail "files of Lean's: $(ls "$lean/artifacts")"
[ "$(ls "$work/scratch" "$work/scratch/a" "$work/scratch/a/b" | grep -c weir-mutants-)" = 2 ] || fail "passes: $(find "$work/scratch")"
landed --clean
grep -q "^landed: 0 worktrees, 0 branches and 0 on GitHub" "$work/out" || fail "a second time it finds more"
echo "landed_test: ok"
