#!/usr/bin/env bash
# bench/perf_counted.sh's test (seconds): `perf stat -x,` output as a hybrid Intel CPU prints it,
# a line per core type's PMU with the one the pinned program did not run on `<not counted>`,
# gives each event the counted line's value; a program that ran on both core types gets the sum;
# `-r N` output (a variance field) and a plain CPU's lines read the same; an event with no
# counted line fails naming it, so a bench never reads an empty cell as zero.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
counted=$here/bench/perf_counted.sh
fail() { echo "perf_counted_test: $*" >&2; exit 1; }
expect() { # WANT EVENT… < input
    local want=$1 got
    shift
    got=$("$counted" "$@") || fail "$* exited $? (want '$want')"
    [ "$got" = "$want" ] || fail "$*: got '$got', want '$want'"
}

# Pinned to a P-core: the E-core PMU's lines are not counted. A software event has one line.
hybrid='# started on Thu Dec 11 05:00:00 2026

1234567,,cpu_core/instructions:u/,987654,100.00,,
<not counted>,,cpu_atom/instructions:u/,0,0.00,,
2345678,,cpu_core/cycles:u/,987654,100.00,,
<not counted>,,cpu_atom/cycles:u/,0,0.00,,
12,,context-switches,1000,100.00,0.012,/sec
3,,page-faults,1000,100.00,0.003,/sec'
expect "1234567 2345678 12 3" instructions:u cycles:u context-switches page-faults <<<"$hybrid"
expect "2345678 1234567" cycles:u instructions:u <<<"$hybrid"

# Moved from a P-core to an E-core: both lines counted, summed; perf's `pmu/event/modifier`
# spelling is the same event.
expect "1500 3000000000" instructions:u cycles:k <<'EOF'
1000,,cpu_core/instructions/u,50,100.00,,
500,,cpu_atom/instructions/u,50,100.00,,
2000000000,,cpu_core/cycles:k/,50,100.00,,
1000000000,,cpu_atom/cycles:k/,50,100.00,,
EOF

# `-r 3`: each value is the runs' mean, the variance a field of its own.
expect "1234.333333 99" instructions:u cycles:u <<'EOF'
1234.333333,,cpu_core/instructions:u/,0.12%,987654,100.00,,
<not counted>,,cpu_atom/instructions:u/,,0,0.00,,
99,,cpu_core/cycles:u/,0.50%,987654,100.00,,
<not counted>,,cpu_atom/cycles:u/,,0,0.00,,
EOF

# A CPU of one core type.
expect "42 7" instructions:u cycles:u <<'EOF'
42,,instructions:u,1000,100.00,,
7,,cycles:u,1000,100.00,,
EOF

# Nothing counted for an event, or no line for it at all: a failure naming it.
for missing in instructions:u branch-misses:u; do
    if out=$("$counted" "$missing" 2>&1 <<<'<not counted>,,cpu_core/instructions:u/,0,0.00,,
<not counted>,,cpu_atom/instructions:u/,0,0.00,,
<not supported>,,cpu_atom/branch-misses:u/,0,0.00,,'); then
        fail "$missing: no counted line, yet it printed '$out'"
    fi
    case $out in *"$missing"*) ;; *) fail "$missing: the failure does not name it: '$out'" ;; esac
done
echo "perf_counted_test: ok"
