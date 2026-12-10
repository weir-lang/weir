# Startup results

## The base against master on a quiet host (2026-12-01, round r11349)

`bench/startup/run.sh` with `CPUS=7` (200 counted runs, three interleaved rounds of 2,000 timed
runs), `w1` the release build of the round's base 0604ababd, `w2` the release build of master
3e6c8fcf0; each program `weir build -O`. Host AMD Ryzen 9 5950X, Linux 7.3.6-3-cachyos; the
one-minute load was under 4. Raw output: `/var/tmp/r11349/Integrator/quiet/startup.md` on the host.

| binary | page faults | instructions:u | instructions:k | malloc calls | syscalls | DT_NEEDED | wall µs |
|---|---|---|---|---|---|---|---|
| rust-empty | 80 | 309741 | 1587533 | 9 | 63 | libgcc_s.so.1 libc.so.6 ld-linux-x86-64.so.2 | 273.6 |
| rust-empty-abort | 80 | 308108 | 1581453 | 9 | 63 | libgcc_s.so.1 libc.so.6 ld-linux-x86-64.so.2 | 268.1 |
| w1-empty | 152 | 308700 | 1776757 | 110 | 57 | libm.so.6 libc.so.6 | 314.3 |
| w1-empty-surface | 152 | 308745 | 1780733 | 110 | 57 | libm.so.6 libc.so.6 | 331.5 |
| w1-hello | 153 | 311698 | 1782162 | 111 | 60 | libm.so.6 libc.so.6 | 330.4 |
| w1-readfile | 158 | 321548 | 1813752 | 112 | 62 | libm.so.6 libc.so.6 | 371.0 |
| w1-pool | 169 | 360773 | 2028360 | 140 | 89 | libm.so.6 libc.so.6 | 443.5 |
| w2-empty | 62 | 142595 | 1248454 | 0 | 34 | libc.so.6 | 253.8 |
| w2-empty-surface | 62 | 142552 | 1252614 | 0 | 34 | libc.so.6 | 253.2 |
| w2-hello | 65 | 145610 | 1279788 | 1 | 39 | libc.so.6 | 262.5 |
| w2-readfile | 74 | 157820 | 1320696 | 2 | 41 | libc.so.6 | 272.3 |
| w2-pool | 82 | 202055 | 1533035 | 30 | 68 | libc.so.6 | 389.7 |

The empty program goes from the base to master: 152 → 62 page faults (Rust 80), 308,700 →
142,595 instructions:u (Rust 309,741), 1,776,757 → 1,248,454 instructions:k (Rust 1,587,533), 110
→ 0 malloc-family calls (Rust 9), 57 → 34 syscalls (Rust 63), libm and libc → libc alone, and
314.3 → 253.8 µs of wall time (Rust 273.6). The two-worker pool, the first use of the worker
table, goes 169 → 82 page faults, 140 → 30 malloc-family calls, 89 → 68 syscalls and 443.5 →
389.7 µs.

## A facility paid for at its first use: the fix on a loaded host (2026-12-01, round r11349)

`bench/startup/run.sh` with `CPUS=7` (200 counted runs, three interleaved rounds of 2,000 timed
runs), `w1` the `weir` built from 9cd0c1377 (the round's device line), `w2` from the fix; both
`cargo build --profile gate`, each program `weir build -O` with clang 23.1.5. Rust: `rustc -O`
(and `-C panic=abort`) of `fn main() {}`, rustc 1.101.0-nightly (db8f076d2 2026-10-03). Host AMD
Ryzen 9 5950X, Linux 7.3.6-3-cachyos, glibc's loader, 96 environment variables; the one-minute
load was 25 to 33 (other streams' builds), so the wall column is a loaded host's.

| binary | page faults | instructions:u | instructions:k | malloc calls | syscalls | DT_NEEDED | wall µs |
|---|---|---|---|---|---|---|---|
| rust-empty | 80 | 309900 | 1596871 | 9 | 63 | libgcc_s.so.1 libc.so.6 ld-linux-x86-64.so.2 | 301.6 |
| rust-empty-abort | 80 | 308389 | 1597018 | 9 | 63 | libgcc_s.so.1 libc.so.6 ld-linux-x86-64.so.2 | 309.1 |
| w1-empty | 152 | 314089 | 1788020 | 111 | 57 | libm.so.6 libc.so.6 | 318.9 |
| w1-empty-surface | 152 | 314194 | 1792073 | 111 | 57 | libm.so.6 libc.so.6 | 306.5 |
| w1-hello | 153 | 317048 | 1797066 | 112 | 60 | libm.so.6 libc.so.6 | 309.9 |
| w1-readfile | 159 | 327834 | 1831555 | 113 | 62 | libm.so.6 libc.so.6 | 353.4 |
| w1-pool | 169 | 367294 | 2045442 | 133 | 91 | libm.so.6 libc.so.6 | 509.9 |
| w2-empty | 62 | 143264 | 1271121 | 0 | 34 | libc.so.6 | 277.7 |
| w2-empty-surface | 62 | 143363 | 1265517 | 0 | 34 | libc.so.6 | 282.7 |
| w2-hello | 65 | 146279 | 1290939 | 1 | 39 | libc.so.6 | 287.2 |
| w2-readfile | 72 | 158615 | 1330635 | 2 | 41 | libc.so.6 | 297.7 |
| w2-pool | 82 | 202229 | 1559674 | 30 | 66 | libc.so.6 | 444.5 |

The malloc column counts every malloc-family call from `execve` to `exit_group`. Wall time a
second way, `taskset -c 7 hyperfine -N --warmup 200 --runs 3000` over the four empty binaries at
once, mean ± σ (min): Rust 325.5 ± 50.8 (296.1), 9cd0c1377 373.3 ± 48.8 (340.8), the fix 244.9 ±
42.0 (220.1), `int main(void) { return 0; }` from `clang -O2` 235.5 ± 43.8 (209.9) µs.

Rerun on the fix merged with SimDeadlock's debd5122e (f3125290e; load 20 to 25), the same
commands: `w2-empty` 62 page faults, 142,487 instructions:u, 1,277,651 instructions:k, 0 malloc
calls, 34 syscalls (the other rows within 2 faults and 800 instructions of the table's); hyperfine
Rust 333.9 ± 34.7 (289.1), 9cd0c1377 375.1 ± 36.4 (324.5), the merge 247.5 ± 34.5 (212.8), C
237.5 ± 33.5 (205.7) µs.

Rerun after the review's fixes (c78d8fedd: the guard's fallback reads the stack's end from the
auxiliary vector at the fault, libm after the `--link-lib` libraries; load 18 to 30), the same
commands: `w2-empty` 62 page faults, 142,786 instructions:u, 1,271,064 instructions:k, 0 malloc
calls, 34 syscalls, libc only; the pool 82 faults, 22 allocations; hyperfine Rust 301.6 ± 22.0
(286.2), 9cd0c1377 335.8 ± 23.2 (318.1), the fix 223.1 ± 26.3 (206.0), C 219.7 ± 31.7 (204.2) µs.

**What went.** At 9cd0c1377 an empty program wrote a 280 KB `Worker` table (`calloc`, then every
slot's descriptors and lock: about 70 page faults) and a 26 KB `DevWorker` table's 256 locks (7
pages), loaded libm, copied 96 environment variables (one `malloc` each) and read the main thread's
stack bounds through `pthread_getattr_np` (`/proc/self/maps`: ten syscalls, six allocations, seven
page faults, about 60 µs alone in a C program: 293.5 → 362.9 µs). Now the tables are zero `.bss`
(locks statically initialised) and a slot is filled in at its first use, libm is linked
`--as-needed`, the environment is copied at the first `Env.var` or `Env.var_at`, and the main
thread's guard is read at its first fault (or at `--confine`, before `/proc` is gone).

**The floor.** Against the empty C program (59 page faults, 128,698 instructions:u, 1,259,717
instructions:k, 30 syscalls, 0 allocations), the empty Weir program's start adds 3 page faults (a
`.bss` page of `rt.c` and one of `rt_dev.c` written by `weir_rt_init`, and libc's stdout data at the
exit's flush), 4 syscalls (`SIGPIPE` ignored, the SIGSEGV and SIGBUS handlers, `sigaltstack`: the
stack-overflow halt must be armed before the first overflow, and a write to a closed pipe must
answer `EPIPE` from the first write on) and about 14,000 user instructions (7,400 in
`weir_rt_init`: `cpuid` for `Cpu` and the `WEIR_CPU`, `WEIR_DEVICE`, `WEIR_RT` reads; the rest in
the loader's longer symbol list and the exit path; callgrind). Everything else is libc's and the
kernel's exec, which the C program pays too. Rust's empty program pays for libgcc_s, a `poll` of
fds 0-2, its own `pthread_getattr_np` and a guarded signal stack.

**Not regressed.** The two-worker pool, the first use of the worker table, starts with 82 page
faults (169) and 30 allocations (133). `examples/http/evented.weir` under `bench/http/run.sh`
(`SERVER_CPUS=7-8 LOAD_CPUS=23-24 QUIET=0 REPS=3 MEAS_S=10`, io_uring, each server measured twice,
the one-minute load 20 to 44): keep-alive 64 connections 167,796 and 170,295 req/s at 9cd0c1377,
178,819 and 172,497 with the fix; 255 connections 187,631 and 201,237 against 202,296 and 204,305;
no keep-alive 43,411 and 38,387 against 39,242 and 38,825; syscalls per request 1.07 and 1.08
against 1.06 and 1.08; instructions per request 22,022 and 23,821 against 21,803 and 22,477; idle
RSS 3,180 KiB against 2,572 (the worker table's pages no longer written).
