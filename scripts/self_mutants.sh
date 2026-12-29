#!/usr/bin/env bash
# scripts/self_mutants.sh [jobs] [part…] [--all]: breaks the checker written in Weir, selfhost/check/
# (part `check`), and the interpreter that monitors it, selfhost/interp/ (part `interp`), one place at a
# time, and says which break no case notices (selfhost/mutants.weir; docs/commands.md "just self-mutants").
#
# The cases are the corpus and what the surface's elaborate to. A mutant is known by what it does and by
# the text of its function, so a pass runs those of the functions that changed since the last, whose
# results are in <git common dir>/weir-background/self-mutants/<part>.record; `--all` runs every one. A pass
# that is stopped leaves there what it came to, and the next goes on from it.
#
# Exit: 0 where no mutant survives that the last pass did not know, 1 where one does, each a line of
# mutants.land/self-<commit>.txt, 2 where it cannot run.
set -uo pipefail
cd "$(dirname "$0")/.."
jobs="" all="" parts=()
for w in "$@"; do
    case $w in
    --all) all=1 ;;
    check | interp) parts+=("$w") ;;
    "") ;;
    *[!0-9]*) echo "usage: scripts/self_mutants.sh [jobs] [check|interp…] [--all]" >&2; exit 2 ;;
    *) jobs=$w ;;
    esac
done
[ ${#parts[@]} != 0 ] || parts=(check interp)
cannot() { echo "self-mutants: $*" >&2; exit 2; }

weir=target/selfhost/weir dir=target/self-mutants
if [ ! -x $weir ] || [ -n "$(find selfhost std -name '*.weir' -newer $weir -print -quit)" ]; then
    just bootstrap || cannot "no weir of this tree"
fi
export WEIR_ROOT=$PWD
mkdir -p $dir/surface mutants.land
records=$(cd "$(git rev-parse --git-common-dir)" && pwd)/weir-background/self-mutants
mkdir -p "$records"
WEIR_BACKEND=own $weir build --unchecked -O selfhost/mutants.weir -o $dir/mutants || cannot "selfhost/mutants.weir does not build"
links=()
for f in rt rt_dev; do
    clang -O1 -w -pthread -c src/native/$f.c -o $dir/$f.o || cannot "src/native/$f.c does not build"
    links+=($dir/$f.o)
done
for l in libc.so.6 libm.so.6; do links+=("$(clang -print-file-name=$l)"); done

# One that the surface refuses has no Core W, and one that holds no `main` is another's module.
rm -f $dir/surface/*.w
export weir dir
git ls-files -- 'tests/surface/accept/*.weir' 'tests/surface/reject/*.weir' | xargs -P "${jobs:-$(nproc)}" -n 16 bash -c '
    for f; do
        to=${f#tests/surface/}; to=$dir/surface/${to//\//-}; to=${to%.weir}.w
        grep -q "^fn main" "$f" && $weir elaborate "$f" >"$to" 2>/dev/null || rm -f "$to"
    done' _
{ git ls-files -- 'tests/corpus/accept/*.w' 'tests/corpus/reject/*.w'; ls $dir/surface/*.w; } >$dir/cases

# Writes what the part being run came to so far, `f` a survivor that no pass has listed.
at="" record=""
save() {
    [ -n "$at" ] && [ -s "$at/results" ] || return 0
    $dir/mutants tell $at --record >"$record.new" && mv "$record.new" "$record"
}
trap save EXIT
trap 'exit 2' HUP INT TERM

head=$(git rev-parse --short=8 HEAD)
out=mutants.land/self-$head.txt
: >"$out"
for part in "${parts[@]}"; do
    known=selfhost/mutants/$part.known
    rm -rf $dir/$part
    at=$dir/$part record=$records/$part.record
    of=(--of selfhost/interp/)
    [ $part = interp ] || of=(--of selfhost/check/ --but selfhost/check/say_ --words Told)
    $dir/mutants build "${of[@]}" selfhost/mutants/of_$part.weir "${links[@]}" --out $at || cannot "$part does not build with its mutants"
    covered=()
    # A file that this program opens lies below where it runs.
    if [ -z "$all" ] && [ -s "$record" ]; then
        cp "$record" $at.record
        covered=(--covered $at.record)
    fi
    run=($dir/mutants sweep $at --jobs "${jobs:-$(nproc)}")
    # On the shortest cases of each, then on every one what those leave.
    "${run[@]}" --steps 2000000 "${covered[@]}" $dir/cases && "${run[@]}" --rest $dir/cases || cannot "the pass over $part stopped"
    is_known=()
    [ ! -e $known ] || is_known=(--known $known)
    $dir/mutants tell $at "${is_known[@]}" >$at.table || cannot "$part has no results"
    sed '/^$/q' $at.table
    $dir/mutants tell $at --fresh "${is_known[@]}" | cut -f1-6 >>"$out"
    save && sed 's/^f /s /' "$record" >"$record.new" && mv "$record.new" "$record" || cannot "cannot write $record"
    at=""
done
if [ -s "$out" ]; then
    echo "self-mutants: $(wc -l <"$out") survivors that no earlier pass knew, listed in $out; triage them (selfhost/mutants/check.known)" >&2
    exit 1
fi
echo "self-mutants: no survivor that an earlier pass did not know"
