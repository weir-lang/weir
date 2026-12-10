#!/usr/bin/env bash
# `just linearize` (scripts/linearize.sh, decision 14003; a second): in a scratch repository whose
# master since `origin/master` holds a landing of one commit, a landing of two cut from an older
# master, and a direct commit, it leaves master linear, each new commit with exactly the files of
# the one it replaces and the messages and author the script promises, moves `refs/weir/mutated`
# along, and moves nothing on `--dry-run`, off master, with uncommitted changes or over an octopus.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$here/target"
work=$(mktemp -d "$here/target/linearize-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
fail() { echo "linearize_test: $*" >&2; exit 1; }
lin() { "$here/scripts/linearize.sh" "$@"; }

cd "$work"
git init -q -b master . && git config user.email t@t && git config user.name t
# Dated in the past, so a commit the script copied instead of keeping gets another id.
export GIT_COMMITTER_DATE=2001-01-01T00:00:00Z GIT_AUTHOR_DATE=2001-01-01T00:00:00Z
commit() { echo "$1" >"$2" && git add -A && git commit -q -m "$1"; }
commit base f && base=$(git rev-parse HEAD)
git update-ref refs/remotes/origin/master "$base"
git checkout -q -b b
commit "fix: b1" b1 && commit "fix: b2" b2
git checkout -q master
git checkout -q -b a
echo a >a && git add -A && git -c user.name=Ann -c user.email=ann@x commit -q -m "feat: a" -m "Why a."
git checkout -q master
commit "chore: early" e && early=$(git rev-parse HEAD)
git merge -q --no-ff -m "Merge branch 'a'" a
git merge -q --no-ff -m "Merge branch 'b'" b
commit "docs: d" d
old=$(git rev-parse HEAD)
unset GIT_COMMITTER_DATE GIT_AUTHOR_DATE
git update-ref refs/weir/mutated "$old"
firsts=$(git rev-list --reverse --first-parent "$base..$old")

lin --dry-run >"$work/out"
[ "$(git rev-parse HEAD)" = "$old" ] || fail "--dry-run moved master"
[ "$(wc -l <"$work/out")" = 4 ] || fail "--dry-run: $(cat "$work/out")"

echo dirty >>f
! lin >/dev/null 2>&1 || fail "ran with uncommitted changes"
git checkout -q f
git checkout -q a
! lin >/dev/null 2>&1 || fail "ran off master"
git checkout -q master

lin >"$work/out"
new=$(git rev-parse HEAD)
[ "$new" != "$old" ] || fail "master did not move"
[ -z "$(git rev-list --merges "$base..$new")" ] || fail "a merge is left"
news=$(git rev-list --reverse "$base..$new")
[ "$(wc -w <<<"$news")" = 4 ] || fail "$(wc -w <<<"$news") commits, not 4"
set -- $news
for f in $firsts; do
    [ "$(git rev-parse "$1^{tree}")" = "$(git rev-parse "$f^{tree}")" ] \
        || fail "$1's files are not those of $f"
    shift
done
set -- $news
[ "$1" = "$early" ] || fail "a direct commit before the first landing was rewritten"
shift
[ "$(git log -1 --format=%B "$1")" = "feat: a

Why a." ] || fail "a one-commit landing's message: $(git log -1 --format=%B "$1")"
[ "$(git log -1 --format=%an "$1")" = Ann ] || fail "a one-commit landing's author"
[ "$(git log -1 --format=%B "$2")" = "fix: b1

fix: b2" ] || fail "a two-commit landing's message: $(git log -1 --format=%B "$2")"
[ "$(git log -1 --format=%s "$3")" = "docs: d" ] || fail "the direct commit's message"
[ "$(git rev-parse "$2^")" = "$1" ] && [ "$(git rev-parse "$1^")" = "$early" ] || fail "not a chain"
[ "$(git rev-parse refs/weir/mutated)" = "$new" ] || fail "refs/weir/mutated did not move"
lin | grep -qF 'already linear' || fail "a second run did not find master linear"

git checkout -q -b o1 "$base" && commit o1 o1
git checkout -q -b o2 "$base" && commit o2 o2
git checkout -q master
git merge -q --no-ff -m octopus o1 o2 >/dev/null
tip=$(git rev-parse HEAD)
! lin >/dev/null 2>&1 || fail "ran over an octopus merge"
[ "$(git rev-parse HEAD)" = "$tip" ] || fail "an octopus moved master"
echo "linearize_test: ok"
