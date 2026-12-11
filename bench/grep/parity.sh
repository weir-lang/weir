#!/usr/bin/env bash
# Ignore-file parity of wgrep with ripgrep on fixture trees (README.md "Ignore files"): builds
# three small trees whose ignore files use gitignore's glob syntax as globset reads it (`{a,b}`
# alternation, nested and with empty alternatives, `?` as one byte, `[…]` classes, runs of
# stars, `**` components, escapes, lines globset refuses) and `.git/info/exclude` (nested, below a
# `.gitignore`, a `.git` that is a file), then compares what each tool prints, sorted, in four
# modes. Prints each difference and exits 1 when there is one.
#   bench/grep/parity.sh WGREP RG [DIR]    DIR: where the trees are built (default a new temporary one)
set -euo pipefail

WGREP=$(realpath "$1")
RG=$(realpath "$2")
DIR=${3:-$(mktemp -d)}
RGFLAGS=(--no-require-git --no-ignore-global --no-ignore-parent)

# tree NAME FILE…: an empty tree NAME in DIR holding each FILE, empty, its directories made.
tree() {
    local name=$1
    shift
    rm -rf "${DIR:?}/$name"
    mkdir -p "$DIR/$name"
    local f
    for f in "$@"; do
        mkdir -p "$DIR/$name/$(dirname -- "$f")"
        : >"$DIR/$name/$f"
    done
}

tree globs x.c x.h x.o foo/f bar/f baz/f src/a/1.txt src/b/1.txt src/c/1.txt src/a/1.md \
    a1 a2 b1 b2 c1 Z1 é1 éé '{lit}' lit fix prefix pfix '{unclosed' unclosed 'stray}' stray \
    ad bd cd bcd d deep/x/er/y.t er/z.t q/deep/k 'a,b' ab trip/b trip/m/b trip/m/n/b \
    sfoo xfoo foox foo2 ']x' '[x' -x ax k/l/m.n k/z/m.n k/l/m.o '{,}x' x '{}e' e 'cl,1' cl1 \
    'q,' q1 zz/a zz/b '{y' y
cat >"$DIR/globs/.gitignore" <<'EOF'
*.{c,h}
{foo,bar}/
src/{a,b}/*.txt
{a,b}{1,2}
\{lit\}
{,pre}fix
{unclosed
stray}
{a,{b,c}}d
**/{deep,er}/**
a,b
trip/***/b
**foo
foo**
[]]x
[[]x
[a-]x
?1
k/{l,z}/*.n
{,}x
{}e
{cl[,]1,zz}
q{1,\,}
[{]y
EOF

tree exclude a.tmp keep.tmp sub/x sub/y sub/z.tmp inner/y inner/a.tmp y wt/a.tmp wt/b .hid \
    .git/config inner/.git/config
mkdir -p "$DIR/exclude/.git/info" "$DIR/exclude/inner/.git/info"
printf '*.tmp\n!keep.tmp\nsub/x\n' >"$DIR/exclude/.git/info/exclude"
printf 'y\n!a.tmp\n' >"$DIR/exclude/inner/.git/info/exclude"
printf 'gitdir: ../elsewhere\n' >"$DIR/exclude/wt/.git"
printf '!sub/z.tmp\n' >"$DIR/exclude/.gitignore"

tree nested a/b/c.log a/b/d.log a/keep.log a/.hidden/x top.log .env deep/1/2/3/4/f.txt
printf '*.log\n!keep.log\n' >"$DIR/nested/.gitignore"
printf '!d.log\n' >"$DIR/nested/a/b/.ignore"
printf 'c.log\n' >"$DIR/nested/a/.rgignore"
printf '!.hidden/\n' >"$DIR/nested/a/.gitignore"
printf '/deep/1/*/3\n' >"$DIR/nested/.ignore"
# Every file holds its own path, so a search prints each file it searches.
(cd "$DIR" && find globs exclude nested -type f ! -name '.*ignore' ! -name exclude ! -path '*/.git' \
    -exec sh -c 'for f; do printf "%s\n" "${f#*/}" >"$f"; done' sh {} +)

status=0
for name in globs exclude nested; do
    for mode in "--files" "--files --hidden" "--files --no-ignore" "-c ."; do
        # shellcheck disable=SC2086
        want=$(cd "$DIR/$name" && "$RG" "${RGFLAGS[@]}" $mode 2>/dev/null | LC_ALL=C sort)
        # shellcheck disable=SC2086
        got=$(cd "$DIR/$name" && "$WGREP" $mode 2>/dev/null | LC_ALL=C sort)
        if [ "$want" != "$got" ]; then
            echo "parity: $name, $mode: wgrep differs from rg"
            diff <(echo "$want") <(echo "$got") || true
            status=1
        fi
    done
done
[ "$status" = 0 ] && echo "parity: wgrep prints what rg prints on every tree and mode"
exit "$status"
