# Retirement: the library `Reclaimer`, the built-in budget it replaced, and a reclaimer strand

## Run of 2026-11-24 (round r10144: the built-in's `reclaim.weir` removed)

`bash bench/retire/run.sh` at commit `092f711d7` with this round's edits to `run.sh` (the
loops over `reclaimer` and `inline` only), `WEIR=target/release/weir` of that tree,
`CPUS=10,11`, gcc -O2, glibc malloc, load average 4.5 on 32 CPUs. Both native binaries print
the model's checksum (`outcome: value 652800000`). The instruction counts are the previous
run's to within 600 (`reclaimer.weir` 1719589552 then); the runs below keep the built-in's row.

| program (20000 rounds of 256, 64-byte blocks) | instructions | per value | over `inline.weir` per value | wall ms |
|---|---|---|---|---|
| `reclaimer.weir` (weir -O) | 1719590109 | 335.9 | 230.8 | 89.5 |
| `inline.weir` (weir -O) | 538108095 | 105.1 | -0.0 | 38.0 |
| `strand inline 20000 256 64 0` (the model) | | | | 78.0 |

| batches | batch | block bytes | work ns | mode | run ms | stall p50 ns | p99 ns | max ns | stall ns per value |
|---|---|---|---|---|---|---|---|---|---|
| 20000 | 256 | 64 | 0 | inline | 76.5 | 1894 | 1944 | 5000 | 7.4 |
| 20000 | 256 | 64 | 0 | strand | 678.6 | 1914 | 3246 | 33323 | 7.3 |
| 20000 | 64 | 64 | 20000 | inline | 418.9 | 421 | 480 | 2605 | 6.6 |
| 20000 | 64 | 64 | 20000 | strand | 426.8 | 40 | 50 | 311 | 0.6 |
| 20000 | 64 | 4096 | 20000 | inline | 767.9 | 4218 | 6623 | 14327 | 66.6 |
| 20000 | 64 | 4096 | 20000 | strand | 780.6 | 40 | 50 | 80722 | 0.6 |
| 2000 | 4096 | 64 | 1000000 | inline | 2129.7 | 32191 | 35888 | 44514 | 7.9 |
| 2000 | 4096 | 64 | 1000000 | strand | 2144.5 | 40 | 50 | 281 | 0.0 |

## Run of 2026-11-21 (round r8900, decision 9075)

`bash bench/retire/run.sh` at commit `0b5507485`, `WEIR=target/release/weir` of that tree,
`CPUS=10,26`, gcc -O2, glibc malloc, on a host at load average 68 on 32 CPUs (eleven streams'
builds and gates): the wall times and the model's rows are that host's, the instruction counts
are not moved by it (callgrind on the same binaries agrees to within 30,000 of 1.9 billion).
The first table adds `reclaimer.weir`, the loop over `std::retire::Reclaimer` (decision 9071).

| program (20000 rounds of 256, 64-byte blocks) | instructions | per value | over `inline.weir` per value | wall ms |
|---|---|---|---|---|
| `reclaim.weir` (weir -O) | 1889329624 | 369.0 | 263.9 | 117.7 |
| `reclaimer.weir` (weir -O) | 1719589552 | 335.9 | 230.8 | 101.7 |
| `inline.weir` (weir -O) | 538107606 | 105.1 | 0.0 | 43.5 |
| `strand inline 20000 256 64 0` (the model) | | | | 90.8 |

| batches | batch | block bytes | work ns | mode | run ms | stall p50 ns | p99 ns | max ns | stall ns per value |
|---|---|---|---|---|---|---|---|---|---|
| 20000 | 256 | 64 | 0 | inline | 89.2 | 2084 | 3988 | 18354 | 8.6 |
| 20000 | 256 | 64 | 0 | strand | 636.5 | 1032 | 2956 | 65614 | 4.1 |
| 20000 | 64 | 64 | 20000 | inline | 427.1 | 571 | 1162 | 9809 | 9.5 |
| 20000 | 64 | 64 | 20000 | strand | 426.2 | 30 | 41 | 359328 | 0.7 |
| 20000 | 64 | 4096 | 20000 | inline | 847.8 | 5130 | 10399 | 82365 | 85.7 |
| 20000 | 64 | 4096 | 20000 | strand | 1090.9 | 30 | 50 | 397751 | 0.8 |
| 2000 | 4096 | 64 | 1000000 | inline | 2193.6 | 45787 | 75363 | 111811 | 11.6 |
| 2000 | 4096 | 64 | 1000000 | strand | 2248.2 | 30 | 100 | 401 | 0.0 |

Reading: the library retires and reclaims for 33.1 fewer instructions per value than the
built-in (230.8 against 263.9 over `inline.weir`). The allocator's share is the same in both
(callgrind: `malloc` 201,604,227, `free` 563,760,319); the rest is the retire and reclaim code,
callgrind's self costs per value: built-in `main` 23.07, `weir_rt_retire_slot` 13.00,
`weir_rt_budget_reclaim` 10.14 and the per-slot glue dispatch `pool_drop` 6.00, less
`inline.weir`'s `main` 11.04, is 41.2; the library's `main` 19.06 (all inlined) less 11.04 is
8.0. The difference is the budget's per-slot glue pointer, which a one-type reclaimer does not
need. The model's rows moved with the load (the strand's first row ran 2.2 times faster than
on 2026-11-03, its tails shorter); the threshold below is unchanged.

## Run of 2026-11-03

`bash bench/retire/run.sh` on 2026-11-03, commit 32be903a + this branch (weir unchanged in the
native slice), `WEIR=target/measure/weir`, gcc -O2, glibc malloc, pinned to CPUs 2 and 3 of 32
on a machine shared with other streams (load average 8–10 during the run; the model's tails
are that machine's). The question is decision 962's, left by decision 2021 for a measurement
(roadmap "Next, in order" item 4): does the built-in's `reclaim` of a budget, which runs the reclaimer on the
retiring thread, stall it enough that a reclaimer strand and a non-blocking `try_refill` must
take its place?

| program (20000 batches of 256, 64-byte blocks) | wall ms |
|---|---|
| `reclaim.weir` (weir -O) | 96.9 |
| `inline.weir` (weir -O) | 34.5 |
| `strand inline 20000 256 64 0` (the model) | 80.9 |

| batches | batch | block bytes | work ns | mode | run ms | stall p50 ns | p99 ns | max ns | stall ns per value |
|---|---|---|---|---|---|---|---|---|---|
| 20000 | 256 | 64 | 0 | inline | 78.8 | 1944 | 2144 | 22472 | 7.6 |
| 20000 | 256 | 64 | 0 | strand | 1371.9 | 2114 | 1985179 | 4536647 | 137.6 |
| 20000 | 64 | 64 | 20000 | inline | 420.0 | 441 | 481 | 3186 | 7.0 |
| 20000 | 64 | 64 | 20000 | strand | 427.6 | 40 | 50 | 61 | 0.6 |
| 20000 | 64 | 4096 | 20000 | inline | 781.6 | 4538 | 6372 | 10870 | 71.2 |
| 20000 | 64 | 4096 | 20000 | strand | 882.4 | 40 | 50 | 3965819 | 88.8 |
| 2000 | 4096 | 64 | 1000000 | inline | 2144.0 | 35567 | 39755 | 88527 | 8.7 |
| 2000 | 4096 | 64 | 1000000 | strand | 2207.7 | 40 | 1923262 | 2958928 | 6.4 |

Reading:

- The model is the native program: its inline mode runs `reclaim.weir`'s loop in 80.9 ms
  against weir's 96.9 ms (the model leaves out the budget's slot count and overrun test).
- Retiring and reclaiming costs 2.8× destroying in place (96.9 against 34.5 ms, about 12 ns
  more per value). Most of it is the batch, not the reclaimer: 256 live blocks overflow
  glibc's per-size thread cache (7 entries), where `inline.weir` frees each block before the
  next `malloc` takes it back.
- The inline stall is the glue's cost, linear in what was retired: 7–9 ns per value owning a
  64-byte block, 71 ns per 4 KiB block; 4096 values stall the retiring thread about 36 µs.
- A strand takes the stall to one atomic store and one load (40 ns at the median) when the
  work between batches covers its run, for 2–13% more run time. When it does not (retire-only,
  the first row) the retiring thread waits for the strand, whose frees of blocks another
  thread allocated cost several times glibc's same-thread free: the run is 17× slower. Its tail
  is the strand's scheduling: 2–4.5 ms waits wherever the strand's thread was descheduled,
  so a real-time thread whose `try_refill` comes back short depends on a thread outside its
  own schedule, where the inline stall depends only on what it retired.

Threshold (recorded in docs/research/m6-ends.md): a reclaimer strand and `try_refill` land
when a program retires from a `realtime` loop that never returns to code where `reclaim` may
run (R-Residual keeps it out of `realtime`), or when its inline reclaim between periods
exceeds about 1% of its period, n·c > 0.01·P: at a 2.67 ms period (128 frames at 48 kHz) more
than about 3,000 retired values owning a small block, or about 375 owning a 4 KiB one, per
period. No program in the repository calls `reclaim` outside the corpus cases and the probe
of decision 2021; std's epoch collector frees inline (decision 2280).
