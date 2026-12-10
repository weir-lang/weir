# Pool results

## Idle-host pass after the runtime round (2026-10-29)

`bench/pool/run.sh` with its defaults on an idle host (right after the HTTP passes in `bench/http/results.md`, same date; load average 17–20 from those passes' own oha), `weir` at 5669f083 (decisions 1741–1743's runtime), Linux 7.3.0-4-cachyos, `/usr/bin/clang`; `perf stat -r 10 -e task-clock` pinned to CPUs 0–3.

| tasks | steps | workers | pool wall ms | pool cpu ms | evented wall ms | evented cpu ms |
|---|---|---|---|---|---|---|
| 4096 | 400000 | 1 | 259.0 ± 0.1 | 258.9 ± 0.04% | 259.0 ± 0.2 | 258.9 ± 0.06% |
| 4096 | 400000 | 4 | 67.8 ± 1.2 | 264.7 ± 0.02% | 66.7 ± 0.0 | 264.9 ± 0.02% |
| 262144 | 100 | 1 | 20.6 ± 0.1 | 19.8 ± 0.60% | 21.0 ± 0.2 | 20.0 ± 0.81% |
| 262144 | 100 | 4 | 18.1 ± 0.1 | 34.7 ± 0.38% | 18.4 ± 0.2 | 34.4 ± 1.66% |

- **Short tasks now gain from workers.** Against decision 1670's idle pass, four workers on 262,144 tasks of 100 steps go 63.5 → 18.1 ms wall and 187.5 → 34.7 ms CPU (`Pool`; `Evented` 62.9 → 18.4 and 187.7 → 34.4): 0.88× one worker's wall time, where they took 3.0×, at 1.75× its CPU, where they took 9.4×. Decisions 1741–1743's shared-host runs had put this row at 28.5–52.3 ms CPU.
- **Long tasks unchanged:** 3.82× faster on four workers at 2.2% more CPU (decision 1670: 3.87×, 2.7%); `Pool` and `Evented` level.

## A ring per shard (decision 1743)

Measured on 2026-10-29 under the other tracks' load, as decision 1742's section: `new` is decision 1742's runtime, `ring` this decision's, both from `pool.weir` with 262,144 tasks of 100 steps, three interleaved `perf stat -r 5` rounds pinned to CPUs 0–3 at load 64 (one-worker rows at load 59), and `perf record -e cycles` on five runs of each at load 51–55.

| binary | allocator | workers | cpu ms | cycles | instructions | context switches | futex calls |
|---|---|---:|---:|---:|---:|---:|---|
| new | glibc | 1 | 21.5 | 95 M | 267.9 M | 1 | 1 |
| ring | glibc | 1 | 22.1 | 98 M | 272.7 M | 1 | 1 |
| new | glibc | 4 | 34.7–49.5 | 152–215 M | 270.9–273.8 M | 41–294 | 21–116 |
| ring | glibc | 4 | 28.5–52.3 | 126–225 M | 277.5–277.9 M | 16–23 | 15–38 |
| new | mimalloc | 4 | 22.7–35.8 | 100–133 M | 210.8–211.3 M | 28–44 | 23–73 |
| ring | mimalloc | 4 | 23.0–24.6 | 99–109 M | 215.2–215.5 M | 17–21 | 22–55 |

- **The walk is gone.** `shard_steal`'s share of the four-worker cycles falls from 3.5–9.8% to 0.3–2.2% (`next_take` 5.8–13.0% → 6.6–9.2%): a batch of 63 is a copy of eight lines of the victim's ring instead of a chase through 63 frames the spawner wrote, so the victim's lock is held that much shorter, and the owner meets it held less often (context switches 41–294 → 16–23).
- **What it costs.** The main shard's ring holds every task the body spawned: 2 MiB for 262,144, grown by doubling through `realloc` (512 page faults more on one worker), and each push and pop computes a masked index: 240.5 → 242.7 M user instructions on one worker by callgrind (+8 a task), 267.9 → 272.7 M with the kernel's. HTTP instructions per request stay level (two interleaved rounds at load 87–238, ring against new: 18.7–18.8k against 18.9–19.1k keep-alive, 56.6–58.0k against 57.8–60.3k without keep-alive on two workers, 66.0–66.5k against 66.1–66.4k on eight).
- CPU and cycles on four workers spread as wide as the change at this load (both binaries' best runs, 28.5 and 34.7 ms, are about 1.3–1.6× one worker's); the profile shares are the comparison.

## Task frames from per-thread magazines (decision 1742)

Measured on 2026-10-29 with the other tracks sharing the host (the load average is named per line; decision 1670's idle-host table below stays the reference). `base` is `weir` at 93316709 (decision 1741's runtime), `new` this decision's, both built `-O` from `pool.weir` with 262,144 tasks of 100 steps; `perf stat -r 5 -e task-clock,instructions,context-switches,page-faults` pinned to CPUs 0–3, futex calls from three `strace -f -c -e trace=futex` runs; `r8` is `new` with an 8 MiB depot instead of 32.

| binary | allocator | workers | load | cpu ms | instructions | context switches | futex calls |
|---|---|---:|---:|---:|---:|---:|---|
| base | glibc | 1 | 21 | 23.5 | 286.2 M | 2 | 0 |
| base | glibc | 4 | 21 | 88.1 | 418.7 M | 9,482 | 678, 360, 293 |
| r8 | glibc | 4 | 21 | 43.5 | 310.1 M | 573 | 85, 359, 115 |
| new | glibc | 1 | 21 | 22.2 | 268.3 M | 0 | 1 |
| new | glibc | 4 | 21 | 33.5 | 271.5 M | 72 | 124, 125, 91 |
| base | mimalloc | 1 | 21 | 16.8 | 197.0 M | 1 | 0 |
| base | mimalloc | 4 | 21 | 38.7 | 205.7 M | 146 | 146, 163, 259 |
| new | mimalloc | 1 | 21 | 17.4 | 208.4 M | 0 | 1 |
| new | mimalloc | 4 | 21 | 31.8 | 212.9 M | 110 | 174, 136, 256 |
| base | glibc | 1 | 120 | 42.9 | 285.8 M | 0 | 0 |
| base | glibc | 4 | 120 | 109.3 | 370.6 M | 5,052 | 1,685, 2,145, 2,380 |
| new | glibc | 1 | 120 | 41.8 | 268.4 M | 1 | 1 |
| new | glibc | 4 | 120 | 64.2 | 274.0 M | 282 | 178, 386, 169 |

- **Where the frames went.** An `LD_PRELOAD` shim counting libc calls: base makes 262,144 `malloc`s of the 104-byte frame on the main thread (the `with` body spawns every task before the `finally`'s workers start) and 262,144 `free`s, three quarters of them on the three worker threads, each a lock of glibc's `main_arena`; new makes the same 262,144 `malloc`s (112 bytes, the frame's class) and 71 `free`s in all: each worker's frames go onto its own magazine, 64 at a time to the depot, whose 32 MiB holds this run's 28 MiB. With an 8 MiB depot (`r8`) 187,000 of them still reach glibc, a magazine at a time from one thread, and the four-worker run costs 1.8× one worker's CPU instead of 1.5×.
- **Four workers against one.** glibc: 3.75× one worker's CPU (88.1 against 23.5 ms) → 1.51× (33.5 against 22.2) at load 21, 2.55× → 1.54× at load 120 (where the base's threads overlap less, so its locks collide less); instructions 419 → 272 M, context switches 9,482 → 72, futex calls 290–680 → 90–125 (the shard locks and the par join). mimalloc: 2.3× → 1.8×.
- **One worker.** Nothing is reused in this run, so the magazines are pure bookkeeping: under glibc 286 → 268 M instructions (the 75,000 frees the depot keeps outweigh the magazine pushes), under mimalloc 197 → 208 M (+42 instructions a task: a miss path through the depot check, a magazine push per free and a depot lock per 64).
- **The spawner refilled from the depot.** A copy of the bench running four `Pool`s of 8,192 tasks one after another on four workers (load 67): base 32,772 frame `malloc`s, new 8,196 (rounds 2–4 take the frames round 1's workers freed); 7.8 → 3.9 ms CPU, 47.9 → 29.7 M instructions; the allocation count is 32,768 for both (`--alloc-count-file`).
- **What remains** (`perf record -e cycles` on new, four workers, glibc): the task's own step 27%; `pthread_mutex_lock` 12% and `next_take` 12%, the owner's pops on the main shard (its `q_len` and `running` atomics, lines every stealer reads) and the wait for the victim's lock while a stealer walks its batch; `shard_steal` 4.4%, 85% of it the 63-link walk; the first touch of 28 MiB of fresh frames by the spawner 9% (`get_page_from_freelist`, page faults; the same 8,331 faults on one worker). `weir_rt_frame_alloc` and `weir_rt_frame_free` are 1.1% and 0.9%.

## Short tasks across workers (decision 1741)

Measured on 2026-10-29 with the other tracks' builds sharing the host; the load average is named with each table, and the idle-host table below stays the reference. `base` is `weir` at c22309cb, `new` this decision's runtime, both built `-O` from the same sources.

`run.sh` with its defaults at load 13–16 (10 runs each, pinned to CPUs 0–3):

| runtime | tasks | steps | workers | pool wall ms | pool cpu ms | evented wall ms | evented cpu ms |
|---|---|---|---|---|---|---|---|
| base | 4096 | 400000 | 1 | 329.4 ± 24.8 | 298.8 ± 2.52% | 298.5 ± 17.3 | 286.2 ± 2.66% |
| base | 4096 | 400000 | 4 | 81.7 ± 3.1 | 287.6 ± 0.99% | 77.7 ± 0.8 | 288.6 ± 0.92% |
| base | 262144 | 100 | 1 | 23.4 ± 0.7 | 22.0 ± 2.99% | 21.9 ± 0.3 | 20.7 ± 0.88% |
| base | 262144 | 100 | 4 | 54.7 ± 0.8 | 112.5 ± 3.99% | 69.7 ± 5.9 | 174.3 ± 6.88% |
| new | 4096 | 400000 | 1 | 274.6 ± 0.5 | 274.2 ± 0.17% | 284.3 ± 4.8 | 283.8 ± 1.69% |
| new | 4096 | 400000 | 4 | 94.2 ± 3.5 | 277.8 ± 0.22% | 96.4 ± 3.2 | 276.5 ± 0.18% |
| new | 262144 | 100 | 1 | 21.9 ± 0.1 | 20.9 ± 0.49% | 23.2 ± 0.7 | 21.9 ± 3.24% |
| new | 262144 | 100 | 4 | 37.3 ± 1.2 | 73.9 ± 9.72% | 35.7 ± 0.6 | 60.6 ± 4.43% |

Where the four-worker short-task CPU goes (`perf stat -r 5` on `pool.weir`'s 262,144 × 100 row, pinned to CPUs 0–3, load 12–20; `mimalloc` is the same binary under `LD_PRELOAD=/usr/lib/libmimalloc.so`, whose per-thread heaps take a remote free without a lock; `no atomic` is a copy of the bench whose tasks skip the shared `fetch_add` unless the chain ends in 0, which none does):

| binary | allocator | workers | cpu ms | context switches | instructions | cycles |
|---|---|---:|---:|---:|---:|---:|
| base | glibc | 1 | 22.6 | 1 | 278.5 M | 101 M |
| base | glibc | 4 | 118.0 | 7,771 | 488.5 M | 505 M |
| new | glibc | 1 | 20.7–21.1 | 1 | 284.7 M | 95–97 M |
| new | glibc | 4 | 87.5–93.2 | 5,963–12,131 | 392–437 M | 357–380 M |
| new | mimalloc | 1 | 15.7–20.4 | 0 | 197.0 M | 72–89 M |
| new | mimalloc | 4 | 42.6–45.7 | 179–191 | 204–206 M | 195–198 M |
| new, no atomic | mimalloc | 1 | 18.2 | 0 | 196.7 M | 80 M |
| new, no atomic | mimalloc | 4 | 38.1 | 118 | 206.5 M | 168 M |

- **The two locks, named.** `strace -f -e futex` on the base binary: 99% of the calls on two words, each hit evenly by all four threads. One is the main thread's shard lock (branch 0 runs on the caller, whose shard holds every task the `with` body spawned): every pop by the owner and every steal took it, and a plain mutex slept at each collision. The other is glibc 2.44's `main_arena.mutex` (libc `.data+0x250ac0`), reached from the worker loop's `weir_rt_heap_free`: a worker frees a task frame the main thread's arena allocated, and this glibc locks the arena on a cross-thread free whatever the size (a C program freeing 262,144 blocks of 104 bytes from four threads: 1,318 futex calls, 3,822 context switches). An arena-backed table is not an answer: a `cross` executor's frames need a portable `Alloc` (R-FrameAlloc rejects `slots()` under an arena), so `Pool`'s frames are root-heap blocks.
- **The scheduler's share, fixed.** A steal now moves a batch of up to 64 (half of what is stealable) to the stealer's own queue, a shard's lock is adaptive, and a finishing worker reads its own shard before the others' (decision 1741): the four-worker CPU falls from 4.3–5.1× one worker's to 3.5–4.3× under glibc (112–184 → 74–93 ms against 21–22), context switches from 7.8–18k to 5–12k, instructions from 488–580 M to 380–437 M, and wall time from 2.3× one worker's to 1.7× (54.7 → 37.3 ms against 22–23). Under mimalloc the same binary runs four workers at 2.1–2.2× one worker's CPU (42.6–45.7 against 15.7–20.4 ms) with 179–191 context switches, in about the same wall time as one worker (16–20 ms): the batches are stolen, the lock spins instead of sleeping.
- **What remains, attributed.** Of the four-worker CPU under glibc (87–93 ms), about 45 ms is the arena lock on the cross-thread free (gone under mimalloc); of the 42.6–45.7 ms left, 7.6 ms is the bench's own contended `fetch_add` (38.1 ms without it) and the rest the stealer's walk of up to 63 nodes under the victim's lock, each node a cache line the main thread wrote, with the owner spinning meanwhile (`pthread_mutex_lock` 14.5% of cycles with mimalloc), and the frames' first touch and page faults on another core (`get_page_from_freelist` 4–5%). Batch sizes 16 and 256 cost 14% and 13% more CPU than 64 under mimalloc, and 256 starves the owner (wall 25 ms). A per-thread free cache for the root heap would not help this shape (the workers only free, so a bounded cache overflows to glibc), and an array ring per shard (a batch move as eight line fetches instead of 63 node walks) is the next scheduler step if a measurement asks for it.

## Idle-host pass (decision 1670)

2026-10-28 (evening), idle host (load average 0.5–0.9 during the run), AMD Ryzen 9 5950X, Linux 7.2.9, clang 23.1.1, `weir` at 11d48774. `bench/pool/run.sh` with its defaults: both programs built `-O` per row, outcomes compared, `perf stat -r 10 -e task-clock` pinned with `taskset -c 0-3`; means with perf's run-to-run spread.

| tasks | steps | workers | pool wall ms | pool cpu ms | evented wall ms | evented cpu ms |
|---|---|---|---|---|---|---|
| 4096 | 400000 | 1 | 256.3 ± 0.2 | 256.1 ± 0.08% | 256.5 ± 0.2 | 256.3 ± 0.07% |
| 4096 | 400000 | 4 | 66.3 ± 0.0 | 263.1 ± 0.03% | 66.6 ± 0.3 | 263.4 ± 0.03% |
| 262144 | 100 | 1 | 20.9 ± 0.1 | 19.9 ± 0.54% | 20.0 ± 0.1 | 19.1 ± 0.53% |
| 262144 | 100 | 4 | 63.5 ± 0.3 | 187.5 ± 0.62% | 62.9 ± 0.3 | 187.7 ± 0.74% |

- **Long tasks scale.** Four workers run the 4,096 long chains 3.87× faster than one, at 2.7% more CPU; `Pool` and `Evented` are level (their workers run the same loop over the same slot table, decision 1440).
- **Short tasks do not.** 262,144 tasks of 100 steps take 3.0× the wall time and 9.4× the CPU on four workers that they take on one, under both executors. Decision 1440's shared-host runs (load 47–123) had put four workers at 49–64 ms CPU against one worker's 22–44; on an idle host the four-worker cost is 187 ms. On four workers, `Pool`'s run makes 21,438 `futex` calls (8,122 failing; `strace -f -c`) and 33,324 context switches, and `perf record` puts 12.6% of its samples in the kernel's queued-spinlock slow path, 7.0% in `futex_wait`, 2.7% in `futex_wake` and 10.4% in glibc's mutex and private-lock paths (`pthread_mutex_lock`/`unlock`, `__lll_lock_wait_private`/`wake_private`), against 8.4% in the task's own step function and 8.0% in the slot table's `shard_pop` and `next_take`. [INFERENCE] Workers sleep and wake around a table that runs dry between tiny tasks; which lock each wait is on is not traced.
