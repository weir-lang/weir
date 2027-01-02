#!/usr/bin/env bash
# scripts/selfhost_tool.py's test (a second), by two programs that stand for the two `weir`: a line
# that differs and is not known fails; an interface that is known to differ fails until it says who
# looked for a hole behind it; a blessing keeps who did, and adds a new line without it.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fail() { echo "selfhost_tool_test: $*" >&2; exit 1; }
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
export TMPDIR=$dir
printf '#!/bin/sh\necho "bound c: C any"\n' >"$dir/rust"
printf '#!/bin/sh\necho "bound c: C"\n' >"$dir/ours"
chmod +x "$dir/rust" "$dir/ours"
a='weir interface $T/examples/wc.weir' b='weir check $T/examples/wc.weir'
printf '%s\n' "$a" "$b" >"$dir/again"
judge() { # WANT [--bless]: the exit status, the output in $out
    local rc=0
    out=$(python3 "$here/scripts/selfhost_tool.py" --ours "$dir/ours" --weir "$dir/rust" \
        --again "$dir/again" --known "$dir/known" "${@:2}") || rc=$?
    [ "$rc" = "$1" ] || fail "exit $rc, want $1: $out"
}
says() { grep -qF -- "$1" <<<"$out" || fail "no '$1' in: $out"; }

echo '# The head.' >"$dir/known"
judge 1
says "DRIFT $a: the two differ"
judge 0 --bless
judge 1
says "DRIFT $a: who looked for a hole behind it?"
if grep -qF "DRIFT $b" <<<"$out"; then fail "a check is asked who looked: $out"; fi

printf '%s\n' '# The head.' "$b" "$a # less: Name" >"$dir/known"
judge 0
judge 0 --bless
[ "$(cat "$dir/known")" = "$(printf '%s\n' '# The head.' "$b" "$a # less: Name")" ] \
    || fail "a blessing did not keep who looked: $(cat "$dir/known")"
# Neither another word nor no name says it.
for mark in '# seen: Name' '# less' '# more:'; do
    printf '%s\n' "$b" "$a $mark" >"$dir/known"
    judge 1
done
echo "selfhost_tool_test: ok"
