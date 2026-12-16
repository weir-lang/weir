# Startup

What a natively built Weir program pays between `execve` and `exit_group`, beside the empty Rust
program. The rule it checks is the runtime's: a facility is paid for at its first use, never at
start (docs/state-machines.md R-Start). `tests/native/startup.rs` keeps it (decision 11714): the
empty program, built at -O0 and at -O2, maps no libm, makes no device object, opens nothing under
`/proc`, makes at most 4 malloc-family calls, and takes at most 8 page faults and 8 syscalls more
than an empty C program run under the same probe. The fault counts are medians over 31 pairs,
alternating which program runs first; every run must succeed.

## Run

    TMPDIR=/var/tmp/x CPUS=7 bench/startup/run.sh path/to/weir [path/to/other/weir ...]

Each `weir` builds, with `weir build -O`, the empty program in Core W (`empty.w`) and in the
surface (`empty.weir`), `examples/hello.weir`, `readfile.weir` (one file read through std's
blocking `Fs`) and `pool.weir` (a two-worker pool whose tasks nap once: the first use of the
device's worker table). `empty.rs` is built with `rustc -O`, and with `-C panic=abort` beside it;
the comparison uses `-O`, Rust's default profile (the two differ by about 1,500 user instructions).
The script needs `perf`, `strace`, `readelf`, `clang` and `rustc`, and prints one markdown row per
binary:

- **page faults, instructions:u, instructions:k**: `perf stat -r $RUNS` (default 200), pinned to
  `$CPUS`. These are the acceptance: counts move little with the host's load.
- **malloc calls**: `alloccount.c` as `LD_PRELOAD`, counting the malloc family (glibc only).
- **syscalls**: `strace -f -c`'s total, `execve` and the loader's included.
- **DT_NEEDED**: `readelf -d`.
- **wall µs**: `perf stat -r $WALL_RUNS` (default 2000) per binary, `$ROUNDS` rounds (default 3)
  interleaving every binary, the median of the rounds' means. On a loaded host it moves by tens of
  percent between rounds: read it beside the counts, never alone.

`results.md` holds the last run. HTTP's steady state, which a change to the worker table could
move, is `bench/http/run.sh`'s (its README).
