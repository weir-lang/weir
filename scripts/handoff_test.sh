#!/usr/bin/env bash
# `just handoff` (docs/agent/rules.md 38, 46; a second): the justfile's own recipe in a scratch
# repository whose `cargo` is a stub and whose inner `just quick` and `just mutants-diff` are
# recorded, not run. It names the commit it gates; every step runs whatever an earlier one found;
# the last line is `handoff: ok` or `handoff: FAILED (<steps>)` with exit 1; the mutation pass
# runs only with a base and a src/ line changed since it, `just model` and the pinned
# `just model-diff` only with a base and a model/ change since it (decision 10030's miss), the
# land recipe's src/check/ matrices only with a base and a src/check/ change since it (10056), the
# playground crate's wasm `cargo check` only with a base and a src/ (std/, Cargo, playground/) change (10057).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$here/target"
work=$(mktemp -d "$here/target/handoff-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
fail() { echo "handoff_test: $*" >&2; echo "--- output:" >&2; cat "$work/out" >&2; exit 1; }

real_just=$(command -v just)
mkdir -p "$work/bin" "$work/repo/src"
# cargo: records its subcommand, fails the one named in $work/fail.
cat >"$work/bin/cargo" <<EOF
#!/bin/sh
echo "cargo \$1" >>"$work/ran"
[ ! -e "$work/fail" ] || [ "\$(cat "$work/fail")" != "\$1" ] || exit 7
EOF
# just: the recipe's inner calls are recorded; anything else is the real one.
cat >"$work/bin/just" <<EOF
#!/bin/sh
case "\$1" in
    quick|mutants-diff) echo "just \$*" >>"$work/ran" ;;
    matrices) echo "just \$*" >>"$work/ran"
        [ ! -e "$work/fail" ] || [ "\$(cat "$work/fail")" != "\$1" ] || exit 7 ;;
    model|model-diff) echo "just \$* pin=\${MODEL_DIFF_PIN:-}" >>"$work/ran"
        [ ! -e "$work/fail" ] || [ "\$(cat "$work/fail")" != "\$1" ] || exit 7 ;;
    *) exec "$real_just" "\$@" ;;
esac
EOF
chmod +x "$work/bin/cargo" "$work/bin/just"
cp "$here/justfile" "$work/repo/justfile"
cd "$work/repo"
git init -q . && git config user.email t@t && git config user.name t
mkdir -p model && echo one >src/a.rs && echo m >model/M.lean && git add -A && git commit -q -m base
base=$(git rev-parse HEAD)
export PATH="$work/bin:$PATH"
run() { local c=0; rm -f "$work/ran"; just handoff "$@" >"$work/out" 2>&1 || c=$?; echo "$c"; }
last() { tail -n 1 "$work/out"; }

c=$(run)
[ "$c" = 0 ] && [ "$(last)" = "handoff: ok" ] || fail "no base: exit $c, last line '$(last)'"
grep -qF 'no base given' "$work/out" && grep -qF 'src/ or model/ owes' "$work/out" \
    || fail "no base: the missing mutation pass and model build are not said"
[ "$(cat "$work/ran")" = "cargo fmt
cargo clippy
cargo test
just quick" ] || fail "no base: steps ran as: $(tr '\n' ';' <"$work/ran")"

c=$(run "$base")
[ "$c" = 0 ] && grep -qF "no src/ line changed since $base" "$work/out" || fail "unchanged src/: exit $c"
grep -qxF "handoff: model/ unchanged since $base, no model build" "$work/out" || fail "unchanged model/: no line"
! grep -q 'just model' "$work/ran" || fail "unchanged model/: a model step ran"
! grep -q mutants-diff "$work/ran" || fail "unchanged src/: the mutation pass ran"
grep -qxF "handoff: src/check/ and the matrices unchanged since $base, no matrices" "$work/out" || fail "unchanged src/check/: no line"
! grep -q 'just matrices' "$work/ran" || fail "unchanged src/check/: the matrices ran"
grep -qxF "handoff: src/, std/, Cargo.toml, Cargo.lock and playground/ unchanged since $base, no playground check" "$work/out" || fail "unchanged src/: no playground line"
! grep -qxF 'cargo check' "$work/ran" || fail "unchanged src/: the playground was checked"

echo two >src/a.rs
c=$(run "$base" 3)
[ "$c" = 0 ] && [ "$(last)" = "handoff: ok" ] || fail "changed src/: exit $c"
grep -qxF "just mutants-diff $base 3" "$work/ran" || fail "changed src/: no mutation pass over the base"
grep -qF 'with uncommitted changes' "$work/out" || fail "a dirty tree is not said"
! grep -q 'just model' "$work/ran" || fail "src/ change only: a model step ran"
grep -qxF 'cargo check' "$work/ran" && grep -qxF 'handoff: playground exit=0 (log target/handoff/playground.log)' "$work/out" \
    || fail "changed src/: the playground was not checked"
echo check >"$work/fail"
c=$(run "$base")
[ "$c" = 1 ] && grep -qxF 'handoff: FAILED (playground)' "$work/out" || fail "failing playground: exit $c"
rm -f "$work/fail"

echo two >model/M.lean
c=$(run "$base")
[ "$c" = 0 ] && [ "$(last)" = "handoff: ok" ] || fail "changed model/: exit $c"
[ "$(grep -E '^(cargo test|just )' "$work/ran" | tr '\n' ';')" = "cargo test;just quick;just model pin=;just model-diff pin=1;just mutants-diff $base;" ] \
    || fail "changed model/: steps ran as: $(tr '\n' ';' <"$work/ran")"
grep -qxF 'handoff: model exit=0 (log target/handoff/model.log)' "$work/out" \
    && grep -qxF 'handoff: model-diff exit=0 (log target/handoff/model-diff.log)' "$work/out" \
    || fail "changed model/: the model steps are not reported"
echo model >"$work/fail"
c=$(run "$base")
[ "$c" = 1 ] && grep -qxF 'handoff: FAILED (model)' "$work/out" || fail "failing model: exit $c"
grep -q 'just model-diff' "$work/ran" || fail "failing model: model-diff did not run"
git checkout -q model

mats=$(sed -n 's/^check_matrices := "\(.*\)"$/\1/p' justfile)
[ -n "$mats" ] || fail "no check_matrices in the justfile"
mkdir -p src/check && echo c >src/check/x.rs && git add src/check/x.rs
rm -f "$work/fail"
c=$(run "$base")
[ "$c" = 0 ] && grep -qxF "just matrices $mats" "$work/ran" || fail "changed src/check/: exit $c, ran $(tr '\n' ';' <"$work/ran")"
grep -qxF 'handoff: matrices exit=0 (log target/handoff/matrices.log)' "$work/out" || fail "changed src/check/: no step line"
[ "$(grep -E '^just (model|matrices|mutants)' "$work/ran" | cut -d' ' -f2 | tr '\n' ';')" = "matrices;mutants-diff;" ] || fail "changed src/check/: order $(tr '\n' ';' <"$work/ran")"
echo matrices >"$work/fail"
c=$(run "$base")
[ "$c" = 1 ] && grep -qxF 'handoff: FAILED (matrices)' "$work/out" || fail "failing matrices: exit $c"
git rm -rfq --cached src/check && rm -rf src/check

echo clippy >"$work/fail"
c=$(run "$base")
# just adds its own `error: recipe … failed` line after the recipe's last.
[ "$c" = 1 ] && grep -qxF 'handoff: FAILED (clippy)' "$work/out" || fail "failing clippy: exit $c"
grep -qxF 'cargo test' "$work/ran" && grep -qxF 'just quick' "$work/ran" && grep -q mutants-diff "$work/ran" \
    || fail "failing clippy: later steps did not run"
echo "handoff_test: ok"
