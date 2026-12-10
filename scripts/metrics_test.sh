#!/usr/bin/env bash
# scripts/metrics.py's command-line forms a gate or a record reads (under a second): the
# "Fuzzer exposure" row of a mutation fuzzer's summary line (`--fuzz-row`, the findings per
# accepted mutant or, with none, the rule of three's 95% bound 3/accepted), its pass-through form
# that `just mutate` and `just mutate-set` end on (`--fuzz-row -`), and one rule's size (`--rule`).
set -euo pipefail
cd "$(dirname "$0")/.."
fail() { echo "metrics_test: $*" >&2; exit 1; }
m() { python3 scripts/metrics.py "$@"; }

got=$(m --fuzz-row 'mutate: 130000 mutants, 25952 accepted, 1658 unparsed, 0 findings' --commit 67ebfcac --seed 1)
[ "$got" = '| 67ebfcac | 1 | 130000 | 25952 | 0 | < 1.16e-04 (95%, 3/25952) |' ] || fail "zero findings: $got"
got=$(m --fuzz-row 'mutate: 196855 mutants, 39657 accepted, 2432 unparsed, 1 findings (1 classes) in 600.2s on 8 workers (WEIR_MUT_SEED=912903511)' --commit 67ebfcac)
[ "$got" = '| 67ebfcac | 912903511 | 196855 | 39657 | 1 | 2.52e-05 (1/39657) |' ] || fail "one finding, the line's seed: $got"
! m --fuzz-row 'mutate: 5 mutants, 3 accepted, 0 unparsed, 0 findings' --commit c >/dev/null 2>&1 || fail "a line naming no seed was given one"

# The pass-through: every line as it came, then the row last; a run with no summary, no row.
run=$'x\nmutate: 5 mutants, 3 accepted, 0 unparsed, 0 findings (0 classes) in 1.0s on 2 workers (WEIR_MUT_SEED=7)\nmutate: slowest: 1 0.1s'
got=$(m --fuzz-row - --commit c <<<"$run")
[ "$got" = "$run"$'\n| c | 7 | 5 | 3 | 0 | < 1.00e+00 (95%, 3/3) |' ] || fail "pass-through: $got"
got=$(m --fuzz-row - --commit c <<<'replay only')
[ "$got" = 'replay only' ] || fail "no summary: $got"

[ "$(m --fuzz-header | head -n1)" = '| commit | seed | mutants | accepted | findings | findings per accepted mutant |' ] || fail "header"

# `--rule`: the words `scripts/metrics.py` counts for clause-equivalents, of any rule.
m --rule R-Loan | grep -qE '^R-Loan: [0-9]+ words in [0-9]+ clauses, [0-9]+\.[0-9] clause-equivalents \(words / 35\), longest clause [0-9]+ words$' || fail "--rule R-Loan: $(m --rule R-Loan)"

# `--kernel-reach` reads a built `weir`; with none it says so and runs nothing.
got=$(m --kernel-reach --weir /nonexistent/weir 2>&1) && fail "--kernel-reach ran with no weir"
[ "$got" = 'metrics: no `weir` binary at /nonexistent/weir: build the tree'"'"'s release binary first' ] || fail "--kernel-reach: $got"
! m --rule R-NoSuchRule >/dev/null 2>&1 || fail "--rule accepted a rule core.md does not state"
echo "metrics_test: ok"
