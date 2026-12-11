#!/usr/bin/env bash
# perf_counted.sh EVENT…: reads `perf stat -x,` output on standard input and prints the count
# of each EVENT, in the order given, on one line with a space between them.
#
#   perf stat -x, -e instructions:u,cycles:u ./prog 2>&1 >/dev/null | bench/perf_counted.sh instructions:u cycles:u
#
# An EVENT is written as it was given to `-e`. A CPU with two kinds of core (Intel's P- and
# E-cores) has a PMU for each, and perf prints a line per PMU, `cpu_core/instructions:u/` and
# `cpu_atom/instructions:u/`, the one the measured program did not run on `<not counted>`: the
# counted lines of an EVENT are summed, so a pinned program's count is its PMU's and a program
# that moved between core types gets the total. Under `-r N` each line is already the mean.
# Exits 1, naming the event, when no line of an EVENT holds a count: a caller never reads an
# empty cell as zero.
set -euo pipefail
[ $# -gt 0 ] || {
    echo "usage: perf_counted.sh EVENT... < perf-stat-x-output" >&2
    exit 2
}
awk -F, -v want="$*" '
BEGIN { n = split(want, events, " ") }
{
    name = $3
    # `pmu/event/` and `pmu/event/modifier` are the event `event` or `event:modifier`.
    if (split(name, part, "/") >= 2) name = part[3] == "" ? part[2] : part[2] ":" part[3]
    if ($1 ~ /^[0-9]+(\.[0-9]+)?$/) {
        sum[name] += $1
        seen[name] = 1
    }
}
END {
    line = ""
    for (i = 1; i <= n; i++) {
        e = events[i]
        if (!(e in seen)) {
            printf "perf_counted.sh: no counted line for %s\n", e > "/dev/stderr"
            exit 1
        }
        # `%.0f`: an integer count past 2^31 printed whole by every awk.
        v = sum[e] == int(sum[e]) ? sprintf("%.0f", sum[e]) : sprintf("%.6f", sum[e])
        line = line (i > 1 ? " " : "") v
    }
    print line
}'
