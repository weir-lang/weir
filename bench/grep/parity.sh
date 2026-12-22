#!/usr/bin/env bash
# Ignore-file parity of wgrep with ripgrep on fixture trees (README.md "Ignore files"): builds
# small trees whose ignore files use gitignore's glob syntax as globset reads it (`{a,b}`
# alternation, nested, with empty alternatives and beside `!`, `/`, `**`, classes and escapes;
# `?` as one byte, `[…]` classes, runs of stars, `**` components, escapes, lines globset refuses,
# lines a hostile checkout could hold: 100,000 bytes, thousands of alternatives, stars and `**`
# that backtracking takes exponential time over), `.git/info/exclude` (nested, below a
# `.gitignore`, a `.git` that is a file), and trees in a repository or not (a `.git` directory,
# empty, a file, a link, a dangling link, a `.jj`, at the root, only in a subdirectory, nested),
# then compares what each tool prints, sorted, in eight modes (four, each with ripgrep's default,
# `.gitignore` read only in a repository, and with `--no-require-git`), from the root and from the
# starting points a tree names; that a pattern holding a `\n` is refused as ripgrep refuses it;
# that binary files named on the command line print what ripgrep's binary mode prints; and, by
# parity_flags.py, that random sets of the other options do. Prints each difference and exits 1
# when there is one.
#   bench/grep/parity.sh WGREP RG [DIR]    DIR: where the trees are built (default a new temporary
#   one, removed at the end), outside any repository, which ripgrep would take each tree to be in
set -euo pipefail

WGREP=$(realpath "$1")
RG=$(realpath "$2")
if [ -n "${3:-}" ]; then
    DIR=$3
else
    DIR=$(mktemp -d)
    trap 'rm -rf "$DIR"' EXIT
fi
RGFLAGS=(--no-ignore-global --no-ignore-parent)
up=$(realpath -m "$DIR")
while :; do
    if [ -e "$up/.git" ] || [ -e "$up/.jj" ]; then
        echo "parity.sh: $DIR is in the repository at $up; build the trees outside one" >&2
        exit 2
    fi
    [ "$up" = / ] && break
    up=$(dirname "$up")
done
mkdir -p "$DIR"

# tree NAME FILE…: a tree NAME in DIR holding each FILE, its directories made, each file holding
# its own path, so a search prints each file it searches.
tree() {
    local name=$1
    shift
    rm -rf "${DIR:?}/$name"
    mkdir -p "$DIR/$name"
    local f
    for f in "$@"; do
        mkdir -p "$DIR/$name/$(dirname -- "$f")"
        printf '%s\n' "$f" >"$DIR/$name/$f"
    done
}
# Where each tree is searched from besides its root with no PATH: `DIR:PATH`, the directory the
# tools run in (`.` the root) and the PATH they are given (none when empty). A directory with a
# `.git` or `.jj` above it is never one, since wgrep cannot see above where it runs.
declare -A STARTS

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
mkdir "$DIR/globs/.git"

tree braces a.b keep.b save.b bd/f cd/f x/cd x/bd anchored amchored sub/anchored sub/amchored \
    ka/1 kb/2 kc/3 q/x1 y1 q/z1 z1 w1 q/w1 a/b c q/a/b q/c e1 g fg q/g o1 '{o' p1 '}m' m n \
    '!bang' bang x.q r '#h' i '[c' t/u/v.tt t/v.tt nest/1.ne nest/2.nf nest/1.n
cat >"$DIR/braces/.gitignore" <<'EOF'
*.b
!{keep,save}.b
{bd,cd}/
/{an,am}chored
{ka,kb}/**
**/{x1,y1}
{**/z1,w1}
{a/b,c}
{e1,{,f}g}
{[}]m,n}
{\{o,p1}
\!{bang,xx}
{*.q,r}
{#h,i}
{[[]c,zz}
t/{u/*,}.tt
nest/{1,2}.n{e,}
EOF
mkdir "$DIR/braces/.git"
STARTS[braces]=".:sub .:q"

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
STARTS[nested]=".:a a: a/b:"

# A repository at the root: `.gitignore` and the exclude count in both modes, and from a PATH
# beneath the root, whose parent the repository is.
tree repo g1 i1 r1 x1 xkeep ok sub/g2 sub/s1 sub/x2 sub/ok sub/h1
mkdir -p "$DIR/repo/.git/info"
printf 'x*\n!xkeep\n' >"$DIR/repo/.git/info/exclude"
printf 'g*\nh*\n' >"$DIR/repo/.gitignore"
printf 'i*\n' >"$DIR/repo/.ignore"
printf 'r*\n' >"$DIR/repo/.rgignore"
printf '!g2\ns*\n' >"$DIR/repo/sub/.gitignore"
STARTS[repo]=".:sub .:./sub/ .:sub/"
# No repository: only `.ignore` and `.rgignore` count unless `--no-require-git`.
tree norepo g1 i1 r1 ok sub/g2 sub/s1 sub/ok
printf 'g*\n' >"$DIR/norepo/.gitignore"
printf 'i*\n' >"$DIR/norepo/.ignore"
printf 'r*\n' >"$DIR/norepo/.rgignore"
printf 's*\n' >"$DIR/norepo/sub/.gitignore"
STARTS[norepo]=".:sub sub:"
# A repository in a subdirectory only: the root's `.gitignore` stops at its top.
tree inner g0 h0 a/g1 a/h1 a/x1 a/i1 b/h1 b/g1
printf 'g*\n' >"$DIR/inner/.gitignore"
printf 'i*\n' >"$DIR/inner/.ignore"
mkdir -p "$DIR/inner/a/.git/info"
printf 'x*\n' >"$DIR/inner/a/.git/info/exclude"
printf 'h*\n' >"$DIR/inner/a/.gitignore"
printf 'h*\n' >"$DIR/inner/b/.gitignore"
STARTS[inner]=".:a .:b a: b:"
# Nested repositories: neither the outer `.gitignore` nor its exclude reaches into the inner.
tree repos g0 x0 y0 h0 in/g1 in/x1 in/y1 in/h1 in/deep/g2 in/deep/x2 mid/m0 mid/in/m1 mid/in/g1
mkdir -p "$DIR/repos/.git/info" "$DIR/repos/in/.git/info" "$DIR/repos/mid/in/.git"
printf 'x*\n' >"$DIR/repos/.git/info/exclude"
printf 'g*\n' >"$DIR/repos/.gitignore"
printf 'y*\n' >"$DIR/repos/in/.git/info/exclude"
printf 'h*\n' >"$DIR/repos/in/.gitignore"
printf 'm*\n' >"$DIR/repos/mid/.gitignore"
STARTS[repos]=".:in .:mid/in .:in/deep .:mid"
# What marks a repository's top: a `.git` file (its gitdir out of reach), an empty `.git`
# directory, a `.jj` directory or file, a `.git` link to a directory; not a dangling link.
tree marks f/g1 e/g2 j/g3 k/g4 k/l/g5 l/g6 l/x6 l/real/f d/g7
printf 'gitdir: /nonexistent/worktrees/f\n' >"$DIR/marks/f/.git"
mkdir "$DIR/marks/e/.git" "$DIR/marks/j/.jj"
: >"$DIR/marks/k/l/.jj"
mkdir -p "$DIR/marks/l/real/info"
printf 'x*\n' >"$DIR/marks/l/real/info/exclude"
ln -s real "$DIR/marks/l/.git"
ln -s nowhere "$DIR/marks/d/.git"
for d in f e j k k/l l d; do printf 'g*\n' >"$DIR/marks/$d/.gitignore"; done
printf '!g5\n' >"$DIR/marks/k/.ignore"
STARTS[marks]=".:k/l .:f d: k:"

# Links that climb out of their directory, followed from the working directory as ripgrep follows
# them: a `.git` that leads nowhere is no top (`a`, and `s/r` in the repository `s`), one that
# leads to a directory is (`b`), and an ignore file or a `.git` reached through one is read
# (`c`, `e`).
tree climb a/g1 a/k1 s/r/a s/r/k b/g2 b/k2 c/x c/y e/x1 e/k1 x
mkdir -p "$DIR/climb/s/.git" "$DIR/climb/real/info"
ln -s ../nowhere "$DIR/climb/a/.git"
ln -s ../nowhere "$DIR/climb/s/r/.git"
ln -s ../real "$DIR/climb/b/.git"
printf 'g*\n' >"$DIR/climb/a/.gitignore"
printf 'a\n' >"$DIR/climb/s/.gitignore"
printf 'g*\n' >"$DIR/climb/b/.gitignore"
printf 'x\n' >"$DIR/climb/rules"
ln -s ../rules "$DIR/climb/c/.gitignore"
printf 'x*\n' >"$DIR/climb/real/info/exclude"
ln -s ../real "$DIR/climb/e/.git"
STARTS[climb]=".:a .:s/r"

# PATHs resolved as ripgrep's `canonicalize` resolves them before it asks which directories over
# one hold a `.git`: a `..` takes the name before it off, a link is followed to its target.
tree paths g k repo/sub/g repo/sub/k plain/g plain/k r/x
mkdir -p "$DIR/paths/a/.git" "$DIR/paths/repo/.git" "$DIR/paths/r/.git"
printf 'g\n' >"$DIR/paths/.gitignore"
printf 'g\n' >"$DIR/paths/repo/sub/.gitignore"
printf 'g\n' >"$DIR/paths/plain/.gitignore"
ln -s repo/sub "$DIR/paths/lnk"
ln -s ../plain "$DIR/paths/r/lnk"
ln -s lnk "$DIR/paths/lnk2"
STARTS[paths]=".:a/.. .:lnk .:r/lnk .:lnk2 .:repo/../repo/sub .:r/lnk/../lnk"

# An anchored rule in a subdirectory's `.gitignore` inside a repository: it holds from that
# subdirectory, as the fenced loop of `wgrep/ignore.weir` must strip the level's prefix, and from
# a PATH to it whatever its form (`sub/`, whose entries get no second `/`).
tree anchored sub/x sub/y sub/d/x x
mkdir -p "$DIR/anchored/.git"
printf '/x\n' >"$DIR/anchored/sub/.gitignore"
STARTS[anchored]=".:sub .:sub/ .:./sub/"

# Lines as the `ignore` crate reads them, each directory's `.ignore` one case: an unclosed `[` is
# a literal (`u1`…`u5`), a line that is not UTF-8 is left out (`n`), a last line's lone `\r` is
# kept and a `\r\n` is not (`r`, `rn`), a tab is no trailing space and an escaped space stays
# (`t`, `e`), byte-order marks (`b`), POSIX classes (`p`), a `**` after a group's `{` (`s`),
# a range stretched (`g`), `**/**` (`w`).
tree lines u1/ab/f 'u1/[c/f' 'u2/a[b' u2/ac u2/ad 'u3/x[' u3/x 'u4/[c/f' u4/k 'u5/#n' 'u5/[c' \
    u5/k n/f n/g "n/$(printf '\xff')" r/.k rn/.k rn/k 't/a	' t/a 'e/a\' 'e/a ' e/a b/a b/b p/1a \
    p/b p/c_ 'p/d:' s/ab s/a/b/f s/a/x/b s/c g/a g/b g/c g/- w/d/f w/g
printf '[c\n' >"$DIR/lines/u1/.ignore"
printf 'a{[b,c}\n' >"$DIR/lines/u2/.ignore"
printf 'x[\n' >"$DIR/lines/u3/.ignore"
printf '[c/\n' >"$DIR/lines/u4/.ignore"
printf '{#n,[c}\n' >"$DIR/lines/u5/.ignore"
printf 'g\n\xff\nf\n' >"$DIR/lines/n/.ignore"
printf '.*\r' >"$DIR/lines/r/.ignore"
printf 'k\r\n.*\r\n' >"$DIR/lines/rn/.ignore"
printf 'a\t\n' >"$DIR/lines/t/.ignore"
printf 'a\\  \n' >"$DIR/lines/e/.ignore"
printf '\xef\xbb\xbf\xef\xbb\xbfa\nb\n' >"$DIR/lines/b/.ignore"
printf '[[:digit:]]*\n[[:foo:]]\nc[[:punct:]]\n' >"$DIR/lines/p/.ignore"
printf 'a{**/b,c}\n' >"$DIR/lines/s/.ignore"
printf '[a-b-c]\n' >"$DIR/lines/g/.ignore"
printf '**/**\n!g\n' >"$DIR/lines/w/.ignore"

# A PATH that is not there, or a link that leads nowhere: reported, status 2.
tree missing k
ln -s nowhere "$DIR/missing/dl"
STARTS[missing]=".:nope .:dl .:k"

# Lines the port read apart from globset, each directory's `.ignore` one: `\/` leaves the empty
# glob, which the crate's `**/` makes every directory (`g1`), kept by `!\/` after `*` (`g1k`); a
# `**` after an escaped `,` in a group reaches past a `/` (`g2`); a range's ends are characters,
# so `[ü-é]` and `[é-à]` run backwards and are no rule (`g3`, `g3b`) and `[à-é]` is the bytes of
# its expression (`g3c`); `.` matches a `\n` (`n1`).
tree apart g1/d/e/h g1/d/g g1/f g1k/d/g g1k/f g2/a/f g2/x/a/g g2/f "g3/$(printf '\xc0')" g3/b \
    "g3b/$(printf '\xb0')" g3b/b "g3c/$(printf '\xb0')" "g3c/$(printf '\xc3')" g3c/b \
    "n1/a/x$(printf '\ny')/b" "n1/a/x$(printf '\ny')/k" n1/k
printf '\\/\n' >"$DIR/apart/g1/.ignore"
printf '*\n!\\/\n' >"$DIR/apart/g1k/.ignore"
printf '{a\\,**}\n' >"$DIR/apart/g2/.ignore"
printf '[\xc3\xbc-\xc3\xa9]\n' >"$DIR/apart/g3/.ignore"
printf '[\xc3\xa9-\xc3\xa0]\n' >"$DIR/apart/g3b/.ignore"
printf '[\xc3\xa0-\xc3\xa9]\n' >"$DIR/apart/g3c/.ignore"
printf 'a/**/b\n' >"$DIR/apart/n1/.ignore"

# Lines a hostile checkout could hold, each directory's `.ignore` one: a group beside 30,000 and
# 100,000 bytes, which an expanding port's recursion overflowed on (`l1`, `l2`); thirteen groups,
# 8,192 alternatives (`many`); six groups holding a `**` over a path 60 directories deep (`deep`)
# and eight stars over a name that ends wrong (`stars`), exponential to backtracking; groups
# nested 100 deep, which globset reads, and 101, which it refuses (`nest`, `nest101`).
deep=$(printf 'x/%.0s' $(seq 60))
tree hostile l1/k l2/k many/aaaaaaaaaaaaa many/abababababbab many/aaaaaaaaaaaa \
    "deep/${deep}b" "deep/${deep}f" "stars/abc$(printf 'a%.0s' $(seq 40))c" stars/aaaaaaaabc \
    nest/a nest/b nest101/a
python3 -c "print('{a,b}' + 'x' * 30000)" >"$DIR/hostile/l1/.ignore"
python3 -c "print('x' * 100000 + '{a,b}')" >"$DIR/hostile/l2/.ignore"
printf '{a,b}%.0s' $(seq 13) >"$DIR/hostile/many/.ignore"
printf '{x/**,y}%.0s' $(seq 6) >"$DIR/hostile/deep/.ignore"
printf 'b\n' >>"$DIR/hostile/deep/.ignore"
printf 'a*a*a*a*a*a*a*a*bc\n' >"$DIR/hostile/stars/.ignore"
python3 -c "print('{' * 100 + 'a' + '}' * 100)" >"$DIR/hostile/nest/.ignore"
python3 -c "print('{' * 101 + 'a' + '}' * 101)" >"$DIR/hostile/nest101/.ignore"

# A PATH through a chain of links to a directory in a repository: the reference ripgrep, a static
# musl build, resolves 39 (`l38`) and gives up at the 40th (`l39`), so beneath `l39` no
# `.gitignore` counts, though the PATH is searched.
tree hops d/g d/k
mkdir "$DIR/hops/.git"
printf 'g\n' >"$DIR/hops/d/.gitignore"
ln -s d "$DIR/hops/l0"
for i in $(seq 1 39); do ln -s "l$((i - 1))" "$DIR/hops/l$i"; done
STARTS[hops]=".:l38 .:l39"

# What a tool prints, sorted, then its exit status; run in the directory given first, its stdin
# empty, so that no tool searches it.
outcome() {
    local at=$1 out rc
    shift
    out=$(cd "$at" && "$@" 2>/dev/null </dev/null) && rc=0 || rc=$?
    printf '%s\n' "$out" | LC_ALL=C sort
    echo "status $rc"
}

# The trees above with no start but their root hold lines globset refuses (`globs`): from a
# subdirectory or a PATH ripgrep reads their parents' ignore files too (`add_parents`) and exits
# 2 for such a line even under `--no-ignore-parent`, which wgrep does not imitate.
status=0
for name in globs braces exclude nested repo norepo inner repos marks climb paths anchored lines \
    missing apart hostile hops; do
    for start in ".:" ${STARTS[$name]:-}; do
        at=${start%%:*}
        path=${start#*:}
        for git in "" --no-require-git; do
            for mode in "--files" "--files --hidden" "--files --no-ignore" "-c ."; do
                # shellcheck disable=SC2086
                want=$(outcome "$DIR/$name/$at" "$RG" "${RGFLAGS[@]}" $git $mode $path)
                # shellcheck disable=SC2086
                got=$(outcome "$DIR/$name/$at" "$WGREP" $git $mode $path)
                if [ "$want" != "$got" ]; then
                    echo "parity: $name, in $at, $git $mode $path: wgrep differs from rg"
                    diff <(echo "$want") <(echo "$got") || true
                    status=1
                fi
            done
        done
    done
done
# A pattern holding a `\n`, with `-F` or not, is refused before any file is read: status 2.
tree newline k
for fixed in "" -F; do
    for pattern in $'k\n' $'a\nk'; do
        # shellcheck disable=SC2086
        want=$(outcome "$DIR/newline" "$RG" "${RGFLAGS[@]}" $fixed -c "$pattern" .)
        # shellcheck disable=SC2086
        got=$(outcome "$DIR/newline" "$WGREP" $fixed -c "$pattern" .)
        if [ "$want" != "$got" ]; then
            echo "parity: newline, $fixed -c $(printf '%q' "$pattern"): wgrep differs from rg"
            diff <(echo "$want") <(echo "$got") || true
            status=1
        fi
    done
done

# Binary files, which ripgrep searches in binary mode when named and in quit mode when walked: a
# match far before a NUL in a matching line, which is not printed, and one after it (`n1`); none
# before a NUL at byte 9 and one far past it (`n2`); none at all (`n0`); `d` holds a copy of `n2`,
# walked. `n1` and `n2` pass 16 MiB, so wgrep maps them when named, and each NUL lies where both
# of ripgrep's strategies see it, mapped or read (README.md "Binary files").
tree binary
mkdir "$DIR/binary/d"
python3 -c "
big = b'filler line without the word\n' * 620000
fill = ''.join(f'line {i} of text\n' for i in range(8000)).encode()
open('$DIR/binary/n1', 'wb').write(big + b'one fn a\n' + fill + b'two fn \0 b\nthree fn c\n')
n2 = b'no match\n\0\n' + big + b'four fn d\n' + fill
open('$DIR/binary/n2', 'wb').write(n2)
open('$DIR/binary/d/n2', 'wb').write(n2)
open('$DIR/binary/n0', 'wb').write(b'\0 nothing\n' + fill)
"
# What a tool prints in DIR/binary: stdout, sorted only where it names more than one path, whose
# order its threads choose; stderr the same; then its exit status.
exact() {
    local rc
    (cd "$DIR/binary" && "$@" >"$DIR/binary.out" 2>"$DIR/binary.err" </dev/null) && rc=0 || rc=$?
    if [ "$paths" = 1 ]; then
        cat "$DIR/binary.out"
        echo "stderr:"
        cat "$DIR/binary.err"
    else
        LC_ALL=C sort "$DIR/binary.out"
        echo "stderr:"
        LC_ALL=C sort "$DIR/binary.err"
    fi
    echo "status $rc"
}
for files in n1 n2 n0 d "n2 d" "n1 n2 n0" "n1 n2 n0 d"; do
    # shellcheck disable=SC2086
    set -- $files
    paths=$#
    for mode in "" -c -l -n; do
        # shellcheck disable=SC2086
        want=$(exact "$RG" "${RGFLAGS[@]}" $mode 'fn ' $files)
        # shellcheck disable=SC2086
        got=$(exact "$WGREP" $mode 'fn ' $files)
        if [ "$want" != "$got" ]; then
            echo "parity: binary, $mode $files: wgrep differs from rg"
            diff <(echo "$want") <(echo "$got") || true
            status=1
        fi
    done
done

# A standard output that fails (decision 14690), as ripgrep 16.0.0 has it: matches into a pipe
# whose reader has gone stop each tool quietly, the one file's output unfinished, so status 1;
# into `/dev/full` each says so and exits 2, ripgrep's words adding the file's path and the
# errno, which wgrep's leave out. RG must be ripgrep itself: a shell's `rg` may be a builtin.
python3 -c "open('$DIR/binary/many', 'w').write('a line fn here\n' * 200000)"
failed() {
    local rc
    # The tool's own status in `tool | head -1`, written by the group rather than the pipeline.
    (cd "$DIR/binary" && { "$@" many </dev/null && rc=0 || rc=$?; echo "$rc" >"$DIR/pipe.rc"; } | head -1 >/dev/null)
    echo "pipe status $(cat "$DIR/pipe.rc")"
    (cd "$DIR/binary" && "$@" many >/dev/full 2>"$DIR/full.err" </dev/null) && rc=0 || rc=$?
    echo "full status $rc: $(sed -E 's/^(rg|wgrep): //; s/^many: //; s/ \(os error [0-9]+\)$//' "$DIR/full.err")"
}
want=$(failed "$RG" "${RGFLAGS[@]}" 'fn ')
got=$(failed "$WGREP" 'fn ')
if [ "$want" != "$got" ]; then
    echo "parity: a failed standard output: wgrep differs from rg"
    diff <(echo "$want") <(echo "$got") || true
    status=1
fi

# Into a pipe whose reader has gone, what counts as matched (decision 14698): ripgrep's parallel
# search, on more than one thread and not of one PATH that is a file, counts a file whose output
# was lost, its single-threaded search does not; a message printed (a PATH not there) makes the
# status 2 whatever matched (decision 14699). `d2` is a directory holding a copy of `many`.
mkdir -p "$DIR/binary/d2"
cp "$DIR/binary/many" "$DIR/binary/d2/many"
piped() {
    local rc
    (cd "$DIR/binary" && { "$@" </dev/null 2>/dev/null && rc=0 || rc=$?; echo "$rc" >"$DIR/pipe.rc"; } | head -1 >/dev/null)
    cat "$DIR/pipe.rc"
}
for args in "-j2 d2" "-j1 d2" "-j2 many" "-j2 many d2" "-j1 many d2" "-j2 no-such-path d2" \
    "-j1 no-such-path many"; do
    # shellcheck disable=SC2086
    want=$(piped "$RG" "${RGFLAGS[@]}" 'fn ' $args)
    # shellcheck disable=SC2086
    got=$(piped "$WGREP" 'fn ' $args)
    if [ "$want" != "$got" ]; then
        echo "parity: a closed pipe, $args: wgrep's status $got, rg's $want"
        status=1
    fi
done

TMPDIR=$DIR "$(dirname "${BASH_SOURCE[0]}")/parity_flags.py" "$WGREP" "$RG" || status=1

[ "$status" = 0 ] && echo "parity: wgrep prints what rg prints on every tree, start and mode"
exit "$status"
