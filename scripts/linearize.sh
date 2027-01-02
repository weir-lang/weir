#!/usr/bin/env bash
# `just linearize [upstream]` (decision 14003): master's history since `upstream` (default
# `origin/master`, what was last pushed) as one plain commit per commit of master's own line, so
# a push carries no merge commit. Each new commit has exactly the files of the commit it replaces,
# a landing's merge that `just land` gated, so nothing is gated again. A landing whose branch is
# one commit keeps that commit's message and author; one of several takes their messages, oldest
# first. A commit master made directly stays itself while nothing before it changed, and is copied
# after a landing. `--dry-run` prints the plan and moves
# nothing. Refuses off master, with uncommitted changes, when `upstream` is not an ancestor, and
# on a merge of more than two parents. Moves `refs/weir/mutated` along when it named the old tip.
set -euo pipefail
dry=0
case "${1:-}" in --dry-run) dry=1; shift ;; esac
upstream=${1:-origin/master}
die() { echo "linearize: $*" >&2; exit 1; }

[ "$(git symbolic-ref --quiet --short HEAD || true)" = master ] || die "not on master"
git diff --quiet && git diff --cached --quiet || die "the checkout has uncommitted changes"
base=$(git rev-parse --verify --quiet "$upstream^{commit}") || die "no commit \`$upstream\`"
old=$(git rev-parse HEAD)
git merge-base --is-ancestor "$base" "$old" || die "\`$upstream\` is not an ancestor of master"
[ "$base" != "$old" ] || { echo "linearize: nothing since $upstream"; exit 0; }
if [ -z "$(git rev-list --merges "$base..$old")" ]; then
    echo "linearize: master is already linear since $upstream"
    exit 0
fi

msg=$(mktemp)
trap 'rm -f "$msg"' EXIT
trim() { sed -e :a -e '/^\n*$/{$d;N;ba' -e '}'; }
new=$base
for c in $(git rev-list --reverse --first-parent "$base..$old"); do
    parents=$(git rev-list --no-walk --parents "$c" | wc -w)
    # A plain commit whose parent is still the chain's tip, as before the first merge, stays itself.
    if [ "$parents" = 2 ] && [ "$(git rev-parse "$c^")" = "$new" ]; then
        new=$c
        echo "${c:0:9} kept $(git log -1 --format=%s "$c")"
        continue
    fi
    case $parents in
        2) from=$c
           git log -1 --format=%B "$c" | trim >"$msg" ;;
        3) commits=$(git rev-list --reverse --no-merges "$c^1..$c^2")
           from=$(tail -n 1 <<<"$commits")
           : >"$msg"
           for b in $commits; do
               [ ! -s "$msg" ] || echo >>"$msg"
               git log -1 --format=%B "$b" | trim >>"$msg"
           done ;;
        *) die "${c:0:9} merges $((parents - 1)) parents" ;;
    esac
    if [ "$dry" = 1 ]; then
        echo "${c:0:9} -> $(head -n 1 "$msg")"
        continue
    fi
    new=$(GIT_AUTHOR_NAME=$(git log -1 --format=%an "$from") \
        GIT_AUTHOR_EMAIL=$(git log -1 --format=%ae "$from") \
        GIT_AUTHOR_DATE=$(git log -1 --format=%aI "$from") \
        git commit-tree "$c^{tree}" -p "$new" -F "$msg")
    echo "${c:0:9} -> ${new:0:9} $(head -n 1 "$msg")"
done
[ "$dry" = 0 ] || exit 0
[ "$(git rev-parse "$new^{tree}")" = "$(git rev-parse "$old^{tree}")" ] \
    || die "the rebuilt tip's files differ from master's; master not moved"
if [ "$(git rev-parse --verify --quiet refs/weir/mutated || true)" = "$old" ]; then
    git update-ref refs/weir/mutated "$new" "$old"
fi
WEIR_INTEGRATOR=1 git reset -q --keep "$new"
echo "linearize: master ${old:0:9} -> ${new:0:9}, $(git rev-list --count "$base..$new") commits since $upstream"
