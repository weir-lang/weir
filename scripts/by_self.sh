#!/usr/bin/env bash
# scripts/by_self.sh quick|rebless|lint [word…]: what the recipe of that name does, by the `weir` that is
# written in Weir and with no Rust (`WEIR_BY=self just quick`; the justfile's `by`). Whatever of the
# recipe still needs the Rust crate is named at the end and not done, so its `ok` is of the rest.
#
# The `weir` is $WEIR, else target/selfhost/weir, which `just bootstrap` makes. It reads this tree's std.
set -uo pipefail
cd "$(dirname "$0")/.."
weir=${WEIR:-$PWD/target/selfhost/weir}
[ -x "$weir" ] || { echo "$1: no $weir: \`just bootstrap\` makes it, from a release's put there or by the Rust one" >&2; exit 2; }
# What it builds with -O its own backend optimises, whether there is a clang or not.
export WEIR_ROOT=$PWD XDG_CACHE_HOME=${XDG_CACHE_HOME:-$PWD/target/test-cache} WEIR_BACKEND=own
dir=target/by-self
mkdir -p "$dir"
bad=()

# Runs a step, its output in a file, shown where it fails.
step() {
    local name=$1 at=$SECONDS; shift
    if "$@" >"$dir/$name.log" 2>&1; then
        echo "$name: ok, $((SECONDS - at)) s"
    else
        # A line that says what failed, with what follows it; else the end.
        grep -E -A3 -m8 'FAILED|error|stale' "$dir/$name.log" | cut -c1-300 || tail -20 "$dir/$name.log"
        echo "$name: FAILED, $((SECONDS - at)) s; $dir/$name.log"
        bad+=("$name")
    fi
}
left() { echo "not without Rust yet: $*"; }
end() {
    [ ${#bad[@]} = 0 ] && { echo "$1: ok"; exit 0; }
    echo "$1: FAILED (${bad[*]})" >&2
    exit 1
}

formatted() { git ls-files -z -- 'std/*.weir' 'selfhost/*.weir' 'wgrep/*.weir' 'examples/*.weir' | xargs -0 "$weir" fmt --check; }

# The programs of examples/, each held to its check: a `main` as a program, any other as a library.
examples() {
    local f rc=0
    while IFS= read -r f; do
        case $f in examples/bugs/*) continue ;; esac
        local lib=--lib; grep -q '^fn main' "$f" && lib=
        "$weir" check $lib --format short "$f" >"$dir/one" 2>&1 || { echo "$f"; cat "$dir/one"; rc=1; }
    done < <(git ls-files -- 'examples/*.weir')
    return $rc
}

records() { if [ -e docs/agent/rules.md ]; then python3 scripts/harness.py lint; else python3 scripts/guarantees.py --check; fi; }

# Each interface of a pattern, a load blessing every module it reaches.
interfaces() {
    local f line rc=0; declare -A seen=()
    while IFS= read -r f; do
        [ -z "${seen[$f]:-}" ] || continue
        "$weir" interface --bless "${f%.*}.weir" >"$dir/one" 2>&1 \
            || "$weir" interface --bless --lib "${f%.*}.weir" >"$dir/one" 2>&1 || { echo "$f"; grep error "$dir/one"; rc=1; }
        while IFS= read -r line; do
            case $line in "wrote "*) echo "$line"; seen[${line#wrote }]=1 ;; *" is current") seen[${line% is current}]=1 ;; esac
        done <"$dir/one"
    done < <([ $# = 1 ] || printf '%s\n' "${@:2}"; git ls-files -- "$1")
    return $rc
}

hints() { "$weir" elaborate tests/surface/accept/A-inline-hints.weir >"$dir/hints" && cat "$dir/hints" >tests/cli/inline-hints.elab; }

what=${1:-}
case $what in
quick)
    shift
    # The cases the repository states, by the gate (selfhost/gate.weir): all, or those a word is in the name of.
    if [ -e selfhost/gate.weir ]; then
        gate=$dir/gate
        # The `weir` of this tree, whose command lines the gate runs (tests/cases).
        for of in gate weir; do
            if [ ! -x $dir/$of ] || [ -n "$(find selfhost std -name '*.weir' -newer $dir/$of -print -quit)" ]; then
                rm -f $dir/$of
                step $of-built "$weir" build --unchecked -O selfhost/$of.weir -o $dir/$of
            fi
        done
        step gate $gate --weir "$PWD/$dir/weir" "$@"
    else
        left "the corpus's cases (tests/corpus.rs, tests/surface.rs)"
    fi
    [ $# = 0 ] || end $what
    step fmt formatted
    step examples examples
    step wgrep "$weir" test wgrep
    step selfhost "$weir" test --native selfhost/tests.weir
    step unicode just by=self unicode
    step lint records
    left "the suites cli, spec, generate, mutate, std_base and std_demand, and src/'s own"
    ;;
rebless)
    step std interfaces 'std/*.iface'
    step selfhost interfaces 'selfhost/*.iface' selfhost/tests.weir selfhost/weir.weir selfhost/wasm.weir selfhost/asm.weir
    step wgrep interfaces 'wgrep/*.iface' wgrep/main.weir
    step hints hints
    step numbers python3 scripts/guarantees.py --write
    git status --short --untracked-files=no
    left "docs/corpus.md and docs/rule-examples.md, src/stdlib/checked.txt (the Rust checker's alone), tests/cli's cost report and doc pages, model/inside.txt"
    ;;
lint)
    step fmt formatted
    step lint records
    left "cargo clippy, which is of the Rust crate alone"
    ;;
*)
    echo "usage: scripts/by_self.sh quick|rebless|lint [word…]" >&2
    exit 2
    ;;
esac
end "$what"
