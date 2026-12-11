# bench/grep results

What `run.sh` printed, newest run first, and what explains each row: README.md says what is measured and how. The newest run: `OUT=/var/tmp/r14010/Walk/grep LINUX=… RG=… BGREP=… CPUSET=9-11,25-27 PIN=9 PIPE=10 CORPORA="linux weir" bench/grep/run.sh` at cc881090a (the tools and the kernel tree those of the run below). The run before it: `OUT=/var/tmp/… LINUX=… BGREP=… RG=… taskset -c 14-15,30-31 bench/grep/run.sh` (the tools and the kernel tree fetched by an earlier run, the same files), then `ONLY=regex-dense` again at 6e4d9fc6b.

## The walk, the opens and ignore files (run of 2026-12-11, commit cc881090a)

Inside an agent session on a shared host again (one-minute load 13–30 that hour), in the same sandbox, where an `openat2` costs 4.06 µs more than an `openat` at one thread and 2.57 µs at six. What changed since the run below (proposed decisions 14135–14139 of round r14010's stream Walk):

- **One name, one `openat`.** `std::fs` opens a single name beneath a directory it holds with `openat(O_NOFOLLOW)` and falls back to `openat2(RESOLVE_BENEATH)` only for a link, with the same confinement (src/native/rt_dev.c `fs_open_name`); LIST reads `getdents64` on the descriptor it holds, rewound under a lock, where it re-opened the directory and added an `fstat` and two `fcntl`s.
- **The walk holds its directories.** wgrep searches a subdirectory on the thread that listed it, opening it and its files by name; it hands work over only while a thread waits: a subdirectory by its path (one `openat2`) or half of a large directory's entries. It lists through a `std::fs::Listing` per directory it is in, whose buffer it keeps, where `read_dir` made a `Buf` a name and listed a large directory again at each doubling of its buffer.
- **Ignore files.** wgrep reads `.gitignore`, `.ignore` and `.rgignore` as ripgrep does with `--no-require-git` (README.md "wgrep"), and two cases measure it.

System calls of one search, `strace -c -f`, wgrep `-O --target-cpu native 'fn '` over the Linux tree at one thread, the round's base (a3e7125f7) against this commit:

| call | a3e7125f7 | cc881090a | rg 16 | bgrep 0.1.6 |
|---|---:|---:|---|---|
| `openat2` | 92,375 | 0 | — | — |
| `openat` | 5,807 | 92,379 | (`open`) | ✓ |
| `close` | 98,182 | 92,379 | ✓ | ✓ |
| `pread64` | 177,546 | 177,546 | `read` | `read` |
| `getdents64` | 11,614 | 11,614 | ✓ | ✓ |
| `fcntl`, `fstat`, `lseek` | 11,606, 5,806, 0 | 0, 3, 5,803 | `fcntl` | `fstat` |

The same search, `perf stat` on cpu 9, the two builds interleaved three times (medians): user instructions 726.5 M → 706.2 M, user cycles 369.8 M → 295.0 M, kernel cycles 2,007.9 M → 1,216.3 M, context switches 92,376 → 1–10. Wall time, hyperfine, one thread: 888.8 ms → 375.9 ms (rg 413.2, bgrep 365.5); six threads: 287.8 → 113.6 ms (rg 121.4, bgrep 104.7), both at e68fb951e, before the walk changed; the table below has the rest.

**One thread, Linux tree.** No wgrep row makes an `openat2` now, so no row carries the penalty. wgrep-native's wall time is the lowest of the three tools on every case but two: the dense regex (1,109.9 ms against bgrep's 874.9 ms, its user instructions 12,821.8 M against 7,459.5 M: `std::regex`'s per-search set-up, "Where wgrep loses" item 3 below) and the case-insensitive literal (382.1 ms against bgrep's 363.1 ms, within the spread; 2,193.3 M instructions against 1,392.8 M, item 2). Its user instructions are below rg's on every case but the dense regex, and below bgrep's on every case but that one, the case-insensitive literal and no match (692.5 M against 607.1 M); with ignore files read, `fn ` takes 857.5 M against bgrep's 1,166.8 M and rg's 1,435.6 M. Its kernel cycles are below rg's on every case and below bgrep's on every case but `-l` (1,243.4 M against 1,228.8 M): 1.11–1.29 G a search where they were 1.7–2.0 G.

**Six threads, Linux tree.** wgrep-native is 0.89–0.95× the faster of rg and bgrep on every case but the dense regex (1.39×) and the case-insensitive literal (1.00×), the `ignoring-files` listing 0.58×; its threads hand 460–1,060 directories or parts over a run, each opened with `openat2`, 1–3 ms of penalty.

**This repository's snapshot.** At one thread wgrep-native is within the spread of bgrep on the searches (34.3 against 34.4 ms on `fn `) and 1.27× on `--files` (6.2 against 4.9 ms); at six threads 1.02–1.12× bgrep on the searches and 1.7–1.8× on the listings, which take 3–6 ms: what is left there is hand-over latency on a tree of 11,862 files, at the same CPU time as bgrep's (task-clock 68 ms against 66 ms on `fn `).

**Parity.** Every case's sorted output is ripgrep's, both trees, the `ignoring` cases included.

## The run of 2026-12-11, commit cc881090a

- host: AMD Ryzen 9 5950X 16-Core Processor, Linux 7.3.7-2-cachyos; one-minute load 19.76 at the start
- cpus: one-thread runs on cpu 9 with their output counted on cpu 10; many-thread runs on cpus 9-11,25-27, wgrep with `-j 6`
- weir: `/home/fbernier/code/weir-Walk/target/release/weir` (weir 0.1.0), commit cc881090a; wgrep built `-O` and `-O --target-cpu native`
- ripgrep: `/var/tmp/r14010/Walk/grep/tools/rg/rg`, ripgrep 16.0.0 (rev 669cb4c755), simd(compile):+SSE2,-SSSE3,-AVX2
- bgrep: `/var/tmp/r14010/Walk/grep/tools/bgrep/bgrep`, bgrep 0.1.6, sha256 f21811a7ea5bdc4d…
- GNU grep: `/usr/bin/grep`, grep (GNU grep) 3.12-modified, locale `C.UTF-8`
- hyperfine 2.0.0; perf version 7.3.7-1; cc (GCC) 16.2.1 20261122
- corpora: Linux 6.12.0 (86618 files, 1476500559 bytes); this repository at cc881090a (11862 files, 58410332 bytes); `linux-c.txt` 1324643212 bytes; `rust-src.txt` 7384531 bytes
- the cases but `ignoring` search every file: rg and bgrep with `--no-ignore --hidden`, wgrep the same; the `ignoring` cases leave out what ignore files name and hidden names: rg and bgrep with `--no-require-git --no-ignore-global --no-ignore-parent`, wgrep with no flag; output piped to `wc -c`; warm page cache

### Opening every file and directory of the Linux tree

`opens.c`: the call the other tools open a path with, and std::fs's; the median of three runs, one thread on cpu 9, 6 on cpus 9-11,25-27.

| call | threads | paths | wall ms | cpu ms | voluntary context switches |
|---|---:|---:|---:|---:|---:|
| `openat` | 1 | 92375 | 96.4 | 96.2 | 1 |
| `openat2-beneath` | 1 | 92375 | 470.8 | 219.3 | 92376 |
| `openat` | 6 | 92375 | 28.2 | 160.8 | 2 |
| `openat2-beneath` | 6 | 92375 | 266.5 | 426.5 | 92382 |

Open penalty: 4.06 µs an open at one thread, 2.57 µs at 6 (wall, `openat2` less `openat`, over 92375 paths).

### linux (`.` in `/var/tmp/r14010/Walk/grep/corpora/linux`)

One thread (`-j1`, GNU grep has one): perf stat counts, medians of 3 runs (millions; context switches); peak RSS, the median over the wall-time runs; wall ms, the median of 15 runs (5 rounds of 3, the tools interleaved) and their spread, (max − min) / median; for wgrep, the `openat2` calls of one run, their open penalty and the wall time less it.

| case | tool | instructions:u M | cycles:u M | cycles:k M | context switches | peak RSS MiB | wall ms | openat2 calls | open penalty ms | wall less penalty ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | rg | 987.4 | 432.7 | 1540.2 | 6 | 7.6 | 436.8 ±9% | — | — | — |
| literal | bgrep | 779.0 | 364.8 | 1349.8 | 20 | 5.1 | 404.0 ±20% | — | — | — |
| literal | grep | 4798.3 | 5115.3 | 1417.3 | 10 | 3.8 | 1525.1 ±5% | — | — | — |
| literal | wgrep | 1307.2 | 410.4 | 1293.0 | 19 | 3.8 | 399.4 ±13% | 0 | 0.0 | 399.4 |
| literal | wgrep-native | 705.5 | 300.1 | 1275.5 | 13 | 3.8 | 356.1 ±13% | 0 | 0.0 | 356.1 |
| rare | rg | 1250.7 | 458.3 | 1505.7 | 9 | 7.6 | 427.5 ±8% | — | — | — |
| rare | bgrep | 701.2 | 350.6 | 1319.5 | 10 | 5.1 | 371.1 ±11% | — | — | — |
| rare | grep | 743.8 | 690.2 | 1322.8 | 8 | 3.8 | 455.2 ±7% | — | — | — |
| rare | wgrep | 1297.3 | 410.3 | 1259.0 | 5 | 3.8 | 370.6 ±8% | 0 | 0.0 | 370.6 |
| rare | wgrep-native | 696.9 | 297.6 | 1286.1 | 8 | 3.8 | 351.6 ±7% | 0 | 0.0 | 351.6 |
| no-match | rg | 1250.3 | 418.2 | 1508.2 | 1 | 7.6 | 444.3 ±8% | — | — | — |
| no-match | bgrep | 607.1 | 298.1 | 1419.5 | 6 | 5.1 | 382.2 ±19% | — | — | — |
| no-match | grep | 1140.4 | 995.9 | 1400.5 | 11 | 3.8 | 547.1 ±10% | — | — | — |
| no-match | wgrep | 1291.5 | 402.5 | 1307.2 | 10 | 3.8 | 398.2 ±14% | 0 | 0.0 | 398.2 |
| no-match | wgrep-native | 692.5 | 277.2 | 1238.3 | 9 | 3.8 | 368.5 ±8% | 0 | 0.0 | 368.5 |
| count | rg | 996.0 | 431.3 | 1536.9 | 7 | 7.6 | 429.1 ±15% | — | — | — |
| count | bgrep | 826.0 | 389.6 | 1408.4 | 7 | 5.1 | 405.9 ±12% | — | — | — |
| count | grep | 4853.0 | 5144.3 | 1423.1 | 17 | 3.8 | 1486.1 ±2% | — | — | — |
| count | wgrep | 1306.9 | 420.8 | 1318.1 | 9 | 3.8 | 380.0 ±9% | 0 | 0.0 | 380.0 |
| count | wgrep-native | 705.1 | 311.2 | 1264.3 | 13 | 3.8 | 346.8 ±10% | 0 | 0.0 | 346.8 |
| files-with-matches | rg | 974.9 | 424.8 | 1405.8 | 6 | 7.6 | 423.3 ±11% | — | — | — |
| files-with-matches | bgrep | 895.6 | 414.2 | 1228.8 | 11 | 4.9 | 387.0 ±12% | — | — | — |
| files-with-matches | grep | 4652.6 | 4922.8 | 1438.3 | 16 | 3.8 | 1416.9 ±7% | — | — | — |
| files-with-matches | wgrep | 1276.8 | 402.4 | 1254.7 | 9 | 3.8 | 371.1 ±21% | 0 | 0.0 | 371.1 |
| files-with-matches | wgrep-native | 688.8 | 292.2 | 1243.4 | 6 | 3.8 | 345.9 ±10% | 0 | 0.0 | 345.9 |
| alternation | rg | 1739.6 | 604.5 | 1737.1 | 6 | 7.9 | 476.8 ±15% | — | — | — |
| alternation | bgrep | 1967.6 | 659.2 | 1566.4 | 31 | 5.3 | 463.5 ±11% | — | — | — |
| alternation | grep | 10967.2 | 4075.4 | 1224.0 | 12 | 3.8 | 1280.4 ±11% | — | — | — |
| alternation | wgrep | 3370.5 | 761.6 | 1110.3 | 32 | 3.8 | 500.3 ±19% | 0 | 0.0 | 500.3 |
| alternation | wgrep-native | 1680.7 | 496.7 | 1112.2 | 28 | 3.8 | 423.2 ±23% | 0 | 0.0 | 423.2 |
| case-insensitive | rg | 2310.1 | 777.0 | 1350.3 | 5 | 7.9 | 458.4 ±13% | — | — | — |
| case-insensitive | bgrep | 1392.8 | 500.6 | 1215.4 | 16 | 5.1 | 363.1 ±6% | — | — | — |
| case-insensitive | grep | 13132.7 | 5874.3 | 1330.3 | 18 | 3.8 | 1558.5 ±3% | — | — | — |
| case-insensitive | wgrep | 4630.9 | 1001.7 | 1154.9 | 16 | 3.8 | 463.8 ±4% | 0 | 0.0 | 463.8 |
| case-insensitive | wgrep-native | 2193.3 | 598.1 | 1149.2 | 14 | 3.8 | 382.1 ±12% | 0 | 0.0 | 382.1 |
| regex | rg | 1361.7 | 460.0 | 1325.0 | 10 | 7.9 | 398.7 ±6% | — | — | — |
| regex | bgrep | 753.4 | 327.9 | 1162.9 | 33 | 5.6 | 338.8 ±8% | — | — | — |
| regex | grep | 1737.0 | 1296.6 | 1238.3 | 16 | 3.8 | 559.3 ±2% | — | — | — |
| regex | wgrep | 1340.4 | 377.8 | 1117.8 | 36 | 3.8 | 337.5 ±3% | 0 | 0.0 | 337.5 |
| regex | wgrep-native | 736.8 | 284.4 | 1123.1 | 34 | 3.8 | 315.9 ±8% | 0 | 0.0 | 315.9 |
| regex-dense | rg | 11321.3 | 4481.1 | 1742.7 | 14 | 7.9 | 1352.7 ±3% | — | — | — |
| regex-dense | bgrep | 7459.5 | 2790.8 | 1320.2 | 47 | 5.6 | 874.9 ±3% | — | — | — |
| regex-dense | grep | 266603.4 | 63646.8 | 1495.5 | 137 | 3.8 | 14514.4 ±3% | — | — | — |
| regex-dense | wgrep | 13504.2 | 4148.3 | 1194.8 | 53 | 3.8 | 1166.2 ±4% | 0 | 0.0 | 1166.2 |
| regex-dense | wgrep-native | 12821.8 | 3910.3 | 1182.8 | 49 | 3.8 | 1109.9 ±3% | 0 | 0.0 | 1109.9 |
| files | rg | 172.9 | 86.4 | 130.5 | 4 | 7.1 | 49.6 ±24% | — | — | — |
| files | bgrep | 172.4 | 59.5 | 115.2 | 54 | 4.8 | 40.6 ±22% | — | — | — |
| files | wgrep | 78.7 | 33.5 | 104.1 | 3 | 3.8 | 31.8 ±3% | 0 | 0.0 | 31.8 |
| files | wgrep-native | 76.4 | 33.2 | 104.5 | 8 | 3.8 | 32.0 ±3% | 0 | 0.0 | 32.0 |
| ignoring | rg | 1435.6 | 627.6 | 1523.1 | 10 | 7.9 | 447.9 ±7% | — | — | — |
| ignoring | bgrep | 1166.8 | 516.2 | 1326.4 | 21 | 5.4 | 381.4 ±13% | — | — | — |
| ignoring | wgrep | 1471.6 | 469.9 | 1248.5 | 21 | 6.2 | 340.1 ±12% | 0 | 0.0 | 340.1 |
| ignoring | wgrep-native | 857.5 | 355.7 | 1183.7 | 16 | 6.3 | 323.7 ±10% | 0 | 0.0 | 323.7 |
| ignoring-files | rg | 620.9 | 260.5 | 197.1 | 3 | 7.9 | 105.0 ±1% | — | — | — |
| ignoring-files | bgrep | 560.0 | 189.1 | 125.9 | 56 | 5.1 | 73.0 ±4% | — | — | — |
| ignoring-files | wgrep | 242.5 | 87.3 | 112.1 | 9 | 6.2 | 46.7 ±3% | 0 | 0.0 | 46.7 |
| ignoring-files | wgrep-native | 227.9 | 83.8 | 111.6 | 7 | 6.4 | 46.0 ±4% | 0 | 0.0 | 46.0 |

6 threads (rg and bgrep by default, wgrep `-j 6`) on cpus 9-11,25-27: wall ms as above; wgrep-native's `openat2` calls in one run (the directories its threads handed over), their penalty and its wall time less it; `ratio` is wgrep-native over the faster of rg and bgrep, as measured and less the penalty.

| case | rg | bgrep | wgrep | wgrep-native | openat2 calls | open penalty ms | wgrep-native less penalty ms | ratio | ratio less penalty |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | 139.7 ±12% | 130.6 ±14% | 124.0 ±10% | 120.0 ±15% | 719 | 1.8 | 118.2 | 0.92 | 0.90 |
| rare | 128.3 ±9% | 122.8 ±14% | 116.3 ±8% | 111.0 ±7% | 703 | 1.8 | 109.2 | 0.90 | 0.89 |
| no-match | 130.3 ±12% | 119.1 ±14% | 115.9 ±8% | 109.9 ±10% | 773 | 2.0 | 107.9 | 0.92 | 0.91 |
| count | 137.1 ±9% | 125.0 ±10% | 118.0 ±13% | 113.2 ±14% | 983 | 2.5 | 110.7 | 0.91 | 0.89 |
| files-with-matches | 133.5 ±19% | 121.4 ±17% | 118.3 ±11% | 108.5 ±20% | 982 | 2.5 | 106.0 | 0.89 | 0.87 |
| alternation | 147.4 ±17% | 157.9 ±19% | 146.2 ±8% | 135.8 ±9% | 624 | 1.6 | 134.2 | 0.92 | 0.91 |
| case-insensitive | 131.2 ±10% | 114.9 ±10% | 137.1 ±5% | 115.3 ±12% | 1060 | 2.7 | 112.6 | 1.00 | 0.98 |
| regex | 117.6 ±8% | 103.7 ±24% | 99.8 ±12% | 94.7 ±10% | 715 | 1.8 | 92.8 | 0.91 | 0.90 |
| regex-dense | 347.9 ±5% | 216.8 ±7% | 308.7 ±6% | 301.0 ±5% | 462 | 1.2 | 299.8 | 1.39 | 1.38 |
| files | 24.3 ±71% | 12.3 ±5% | 11.7 ±15% | 11.7 ±15% | 430 | 1.1 | 10.6 | 0.95 | 0.86 |
| ignoring | 130.0 ±4% | 111.4 ±10% | 104.7 ±7% | 99.2 ±7% | 832 | 2.1 | 97.0 | 0.89 | 0.87 |
| ignoring-files | 35.8 ±5% | 27.7 ±4% | 16.3 ±14% | 16.1 ±13% | 547 | 1.4 | 14.7 | 0.58 | 0.53 |

Output, sorted, against ripgrep's (sha256, first 12 digits; lines), at 6 threads.

| case | rg | lines | others |
|---|---|---:|---|
| literal | e1a45edc0e6a | 11497 | all the same |
| rare | 8b9142cd176c | 28 | all the same |
| no-match | e3b0c44298fc | 0 | all the same |
| count | 8bb2744ca574 | 2213 | all the same |
| files-with-matches | 35ab1fd5a46a | 2213 | all the same |
| alternation | 4c7537b31e0c | 21588 | all the same |
| case-insensitive | 36400f311111 | 6739 | all the same |
| regex | d80361e16d18 | 19180 | all the same |
| regex-dense | 0fec6da2bb2b | 61375 | all the same |
| files | a7292e7f571b | 86618 | all the same |
| ignoring | e1a45edc0e6a | 11497 | all the same |
| ignoring-files | 786404ad1831 | 86615 | all the same |

### weir (`.` in `/var/tmp/r14010/Walk/grep/corpora/weir`)

One thread (`-j1`, GNU grep has one): perf stat counts, medians of 3 runs (millions; context switches); peak RSS, the median over the wall-time runs; wall ms, the median of 15 runs (5 rounds of 3, the tools interleaved) and their spread, (max − min) / median; for wgrep, the `openat2` calls of one run, their open penalty and the wall time less it.

| case | tool | instructions:u M | cycles:u M | cycles:k M | context switches | peak RSS MiB | wall ms | openat2 calls | open penalty ms | wall less penalty ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | rg | 127.4 | 66.6 | 150.7 | 2 | 7.6 | 43.8 ±6% | — | — | — |
| literal | bgrep | 85.8 | 41.0 | 123.6 | 70 | 5.3 | 34.4 ±16% | — | — | — |
| literal | grep | 236.1 | 289.5 | 139.4 | 8 | 4.0 | 89.9 ±4% | — | — | — |
| literal | wgrep | 111.6 | 43.9 | 127.6 | 24 | 3.8 | 35.7 ±9% | 0 | 0.0 | 35.7 |
| literal | wgrep-native | 83.3 | 39.3 | 118.7 | 21 | 3.8 | 34.3 ±21% | 0 | 0.0 | 34.3 |
| rare | rg | 88.4 | 42.8 | 124.9 | 4 | 7.6 | 38.7 ±9% | — | — | — |
| rare | bgrep | 59.5 | 30.7 | 104.6 | 6 | 5.4 | 31.8 ±5% | — | — | — |
| rare | grep | 76.3 | 71.5 | 114.6 | 1 | 4.0 | 42.5 ±6% | — | — | — |
| rare | wgrep | 86.2 | 33.2 | 113.0 | 2 | 3.8 | 33.6 ±8% | 0 | 0.0 | 33.6 |
| rare | wgrep-native | 60.8 | 28.3 | 111.2 | 6 | 3.8 | 32.5 ±6% | 0 | 0.0 | 32.5 |
| no-match | rg | 88.0 | 40.1 | 129.6 | 5 | 7.6 | 41.3 ±10% | — | — | — |
| no-match | bgrep | 56.6 | 28.5 | 114.4 | 5 | 5.1 | 34.2 ±12% | — | — | — |
| no-match | grep | 59.8 | 48.5 | 116.8 | 2 | 4.0 | 40.5 ±10% | — | — | — |
| no-match | wgrep | 86.1 | 33.2 | 116.2 | 4 | 3.8 | 36.4 ±9% | 0 | 0.0 | 36.4 |
| no-match | wgrep-native | 60.7 | 28.3 | 112.2 | 6 | 3.8 | 35.2 ±15% | 0 | 0.0 | 35.2 |
| count | rg | 172.6 | 90.4 | 180.5 | 7 | 7.6 | 64.2 ±12% | — | — | — |
| count | bgrep | 84.5 | 43.4 | 114.5 | 10 | 5.3 | 37.9 ±43% | — | — | — |
| count | grep | 219.2 | 280.1 | 120.0 | 7 | 4.3 | 93.4 ±7% | — | — | — |
| count | wgrep | 108.6 | 42.5 | 114.0 | 9 | 3.8 | 39.3 ±10% | 0 | 0.0 | 39.3 |
| count | wgrep-native | 80.0 | 38.0 | 121.4 | 6 | 3.8 | 38.3 ±10% | 0 | 0.0 | 38.3 |
| files-with-matches | rg | 133.9 | 73.9 | 165.5 | 2 | 7.6 | 59.0 ±18% | — | — | — |
| files-with-matches | bgrep | 66.6 | 32.8 | 93.1 | 11 | 5.2 | 33.7 ±10% | — | — | — |
| files-with-matches | grep | 83.4 | 108.0 | 104.4 | 6 | 4.0 | 52.8 ±13% | — | — | — |
| files-with-matches | wgrep | 60.3 | 27.5 | 100.6 | 6 | 3.8 | 33.4 ±11% | 0 | 0.0 | 33.4 |
| files-with-matches | wgrep-native | 47.4 | 24.9 | 100.4 | 3 | 3.8 | 32.5 ±13% | 0 | 0.0 | 32.5 |
| alternation | rg | 106.5 | 45.2 | 124.9 | 6 | 7.9 | 40.1 ±10% | — | — | — |
| alternation | bgrep | 106.8 | 39.9 | 104.3 | 5 | 5.2 | 34.7 ±11% | — | — | — |
| alternation | grep | 429.1 | 138.1 | 128.2 | 8 | 4.0 | 57.8 ±11% | — | — | — |
| alternation | wgrep | 164.2 | 46.1 | 121.9 | 5 | 3.8 | 37.5 ±11% | 0 | 0.0 | 37.5 |
| alternation | wgrep-native | 96.0 | 35.1 | 134.7 | 2 | 3.8 | 34.3 ±11% | 0 | 0.0 | 34.3 |
| case-insensitive | rg | 164.0 | 70.8 | 138.4 | 6 | 7.9 | 46.2 ±6% | — | — | — |
| case-insensitive | bgrep | 90.7 | 40.7 | 116.5 | 52 | 5.4 | 35.3 ±7% | — | — | — |
| case-insensitive | grep | 445.1 | 172.1 | 122.3 | 8 | 4.2 | 66.7 ±4% | — | — | — |
| case-insensitive | wgrep | 167.1 | 54.5 | 116.7 | 24 | 4.0 | 39.1 ±19% | 0 | 0.0 | 39.1 |
| case-insensitive | wgrep-native | 112.1 | 44.6 | 117.6 | 28 | 4.1 | 36.9 ±4% | 0 | 0.0 | 36.9 |
| regex | rg | 152.0 | 61.3 | 130.6 | 1 | 10.3 | 46.0 ±8% | — | — | — |
| regex | bgrep | 64.8 | 33.1 | 109.7 | 4 | 5.6 | 34.0 ±20% | — | — | — |
| regex | grep | 159.5 | 122.9 | 117.8 | 2 | 4.3 | 56.1 ±10% | — | — | — |
| regex | wgrep | 94.8 | 38.4 | 113.3 | 3 | 3.9 | 36.2 ±17% | 0 | 0.0 | 36.2 |
| regex | wgrep-native | 68.6 | 33.3 | 114.3 | 5 | 3.8 | 35.3 ±44% | 0 | 0.0 | 35.3 |
| regex-dense | rg | 729.1 | 305.7 | 188.9 | 3 | 10.3 | 112.6 ±4% | — | — | — |
| regex-dense | bgrep | 547.9 | 208.8 | 112.6 | 11 | 5.6 | 75.8 ±11% | — | — | — |
| regex-dense | grep | 21897.2 | 5220.8 | 132.5 | 12 | 4.4 | 1222.4 ±8% | — | — | — |
| regex-dense | wgrep | 626.4 | 222.9 | 108.6 | 10 | 4.0 | 78.1 ±6% | 0 | 0.0 | 78.1 |
| regex-dense | wgrep-native | 590.9 | 213.0 | 109.5 | 9 | 4.1 | 76.0 ±3% | 0 | 0.0 | 76.0 |
| files | rg | 28.0 | 12.5 | 14.6 | 1 | 7.1 | 6.7 ±9% | — | — | — |
| files | bgrep | 23.1 | 7.6 | 11.2 | 9 | 5.1 | 4.9 ±14% | — | — | — |
| files | wgrep | 16.9 | 7.4 | 16.8 | 1 | 3.8 | 6.0 ±9% | 0 | 0.0 | 6.0 |
| files | wgrep-native | 16.4 | 7.3 | 16.8 | 1 | 3.8 | 6.2 ±9% | 0 | 0.0 | 6.2 |
| ignoring | rg | 138.5 | 71.2 | 128.8 | 4 | 7.9 | 46.7 ±4% | — | — | — |
| ignoring | bgrep | 90.9 | 42.5 | 108.4 | 69 | 5.5 | 35.8 ±7% | — | — | — |
| ignoring | wgrep | 118.5 | 45.5 | 111.3 | 21 | 3.8 | 36.6 ±4% | 0 | 0.0 | 36.6 |
| ignoring | wgrep-native | 89.5 | 40.3 | 110.3 | 22 | 3.8 | 35.4 ±3% | 0 | 0.0 | 35.4 |
| ignoring-files | rg | 39.2 | 17.4 | 16.3 | 0 | 7.4 | 8.4 ±13% | — | — | — |
| ignoring-files | bgrep | 28.3 | 9.5 | 11.3 | 8 | 5.1 | 5.6 ±11% | — | — | — |
| ignoring-files | wgrep | 23.9 | 9.5 | 17.0 | 2 | 3.8 | 6.7 ±5% | 0 | 0.0 | 6.7 |
| ignoring-files | wgrep-native | 22.8 | 9.2 | 16.9 | 0 | 3.8 | 6.9 ±13% | 0 | 0.0 | 6.9 |

6 threads (rg and bgrep by default, wgrep `-j 6`) on cpus 9-11,25-27: wall ms as above; wgrep-native's `openat2` calls in one run (the directories its threads handed over), their penalty and its wall time less it; `ratio` is wgrep-native over the faster of rg and bgrep, as measured and less the penalty.

| case | rg | bgrep | wgrep | wgrep-native | openat2 calls | open penalty ms | wgrep-native less penalty ms | ratio | ratio less penalty |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | 25.0 ±21% | 11.9 ±11% | 13.3 ±20% | 13.2 ±18% | 92 | 0.2 | 13.0 | 1.12 | 1.10 |
| rare | 16.5 ±30% | 11.0 ±11% | 12.1 ±17% | 12.0 ±38% | 119 | 0.3 | 11.7 | 1.09 | 1.07 |
| no-match | 17.0 ±13% | 11.6 ±13% | 12.5 ±19% | 12.7 ±21% | 112 | 0.3 | 12.4 | 1.09 | 1.06 |
| count | 32.3 ±31% | 13.9 ±18% | 14.6 ±18% | 14.3 ±31% | 88 | 0.2 | 14.1 | 1.03 | 1.02 |
| files-with-matches | 31.4 ±7% | 11.3 ±9% | 12.7 ±16% | 12.4 ±19% | 112 | 0.3 | 12.1 | 1.10 | 1.07 |
| alternation | 16.6 ±17% | 11.6 ±19% | 12.6 ±23% | 12.0 ±34% | 98 | 0.3 | 11.8 | 1.04 | 1.01 |
| case-insensitive | 20.2 ±12% | 12.1 ±28% | 13.9 ±16% | 13.5 ±10% | 143 | 0.4 | 13.1 | 1.11 | 1.08 |
| regex | 21.6 ±10% | 12.2 ±14% | 13.5 ±20% | 13.4 ±38% | 128 | 0.3 | 13.1 | 1.10 | 1.08 |
| regex-dense | 39.7 ±26% | 20.2 ±66% | 22.0 ±33% | 21.7 ±36% | 105 | 0.3 | 21.5 | 1.08 | 1.06 |
| files | 7.1 ±22% | 3.1 ±11% | 6.2 ±26% | 5.5 ±29% | 136 | 0.3 | 5.2 | 1.77 | 1.66 |
| ignoring | 24.5 ±13% | 11.7 ±6% | 13.0 ±25% | 12.5 ±25% | 82 | 0.2 | 12.3 | 1.07 | 1.05 |
| ignoring-files | 7.3 ±23% | 3.5 ±13% | 5.7 ±37% | 5.9 ±33% | 145 | 0.4 | 5.5 | 1.69 | 1.58 |

Output, sorted, against ripgrep's (sha256, first 12 digits; lines), at 6 threads.

| case | rg | lines | others |
|---|---|---:|---|
| literal | 57aac3c45086 | 51355 | all the same |
| rare | d347b1df07f6 | 394 | all the same |
| no-match | 15eb27c70c27 | 2 | all the same |
| count | 668db3953c6d | 11340 | all the same |
| files-with-matches | bf022ecf0b3a | 11340 | all the same |
| alternation | 73b28fd4e091 | 22 | all the same |
| case-insensitive | 018cc4181021 | 21250 | all the same |
| regex | 87037a14173d | 1471 | all the same |
| regex-dense | 7ef0e5b83c8d | 11213 | all the same |
| files | 7bf78f42094d | 11862 | all the same |
| ignoring | 57aac3c45086 | 51355 | all the same |
| ignoring-files | 7e28daaf7153 | 11837 | all the same |

### Binaries

| program | bytes |
|---|---:|
| wgrep, baseline | 706040 |
| wgrep, native | 677368 |
| rg | 5220648 |
| bgrep | 3120136 |

## What the tables say (run of 2026-12-11, commit 2c439f1bb; regex-dense rows at 6e4d9fc6b)

The tables below are one run of `run.sh` inside an agent session on a shared host (one-minute load 5–19 during it), so wall times spread 5–40% and every wgrep row carries the open penalty this sandbox adds (3.80 µs an open at one thread here, 2.34 µs at four; other runs that day measured 5.58 and 6.13). The `perf stat` counts are the columns to read. The regex-dense rows were measured again after wgrep moved to `shortest_match_at` (6e4d9fc6b; that run's open penalty, 4.45 µs an open at one thread and 2.35 µs at four, is the one in those rows); the other cases' user instructions moved by less than 0.5% with that change (Linux tree, one thread).

**User space, one thread, native build.** On the literal cases (`fn `, a rare literal, no match, `-c`, `-l`) and the sparse regex, wgrep executes fewer user instructions than ripgrep and about bgrep's: Linux tree literal 821 M against rg 987 M and bgrep 779 M, cycles 407 M against 415 M and 351 M; the 1.32 GB file 501 M against 426 M (rg, which maps the file) and 370 M. Three cases lose, all in `std::regex`'s search, not in wgrep: the alternation (2,899 M against rg's 1,740 M, 1.67×), the case-insensitive literal (3,521 M against bgrep's 1,393 M, 2.5×; rg 2,310 M) and the dense `\w+\(` (14,720 M against bgrep's 7,460 M, 2.0×; rg 11,309 M). At the x86-64 baseline (`-O` alone) every search through `std::regex`'s literal searchers costs about twice the native build's instructions (literal 1,561 M against 821 M; alternation 8,563 M against 2,899 M; case-insensitive 9,860 M against 3,521 M): they are 16-byte searches where ripgrep, built for the same baseline, picks AVX2 at run time.

**Kernel, one thread.** wgrep's kernel cycles are 1.7–2.0 G on the Linux tree against 1.1–1.3 G for rg and bgrep. The difference is the sandbox's `openat2`: one context switch per open (92,377 in every wgrep row, 3–70 for the others) and, at one thread, about the wall time the penalty column states. Without it wgrep's system calls per file are as few as the others': one open, two `pread`s (the second answers 0), one close, where rg makes one open, one `fcntl`, three reads and a close, and bgrep an open, an `fstat`, a read and a close (`strace -c`, Linux tree, `fn `).

**Wall time.** At one thread, less the penalty, wgrep-native is within the spread of rg and bgrep on every case of the Linux tree but the dense regex (1.59× bgrep's, 1.03× rg's), the alternation and case-insensitive cases included although it executes more instructions there; on the 1.32 GB file it is within the spread of both on the literal cases, 1.24× rg on the alternation, 1.40× bgrep on the case-insensitive literal and 1.78× bgrep on the dense regex. At four threads the measured ratio is 1.6–2.0× on the Linux tree and 1.8–3.1× on this repository: the penalty there, 217 ms on the Linux tree, is most of wgrep's time, and the "less penalty" ratio (0.15–0.55, 1.23 on the dense regex) over-corrects, since four threads' opens do not all wait on the supervisor one after another; it bounds the gap from below, and a run from a plain shell gives the real figure. GNU grep 3.12 in `C.UTF-8` is 1.2–17× slower than the fastest tool, most where a regex or a common literal decides (its dense `\w+\(` takes 14.6 s on the Linux tree, bgrep 0.86 s).

**Peak RSS.** wgrep 3.8–4.2 MiB (hyperfine's floor), bgrep 5.0–5.6, rg 7.1–14.9 MiB on trees and small files and 1,271 MiB on the 1.32 GB file, which it maps whole.

## What each tool is bound by

ripgrep 16.0.0 and bgrep 0.1.6 ship stripped, and the host does not expose kernel symbols to this user (`kptr_restrict`), so `perf record` names neither tool's functions nor the kernel's; the split below is `perf stat`'s user and kernel cycles and `strace -c`'s time per system call.

| tool, case | user cycles | kernel cycles | kernel time by call (`strace -c`) |
|---|---:|---:|---|
| rg, Linux tree, `fn `, one thread | 415 M (26%) | 1,195 M (74%) | read 49%, open 20%, close 14%, fcntl 12%, getdents64 4% |
| bgrep, the same | 351 M (24%) | 1,093 M (76%) | read 32%, openat 27%, close 19%, fstat 17%, getdents64 5% |
| wgrep-native, the same | 407 M (17%) | 1,982 M (83%) | pread64 39%, openat2 37%, close 16%, getdents64 4% |
| rg, Linux tree, `-c '\w+\('` | 4,483 M (73%) | 1,668 M (27%) | |
| bgrep, the same | 2,795 M (70%) | 1,198 M (30%) | |
| rg, 1.32 GB file, `fn ` | 311 M (66%) | 162 M (34%) | munmap 99% (one `mmap` of the file) |
| bgrep, the same | 142 M (26%) | 405 M (74%) | read 100% (5,058 reads of 256 KiB) |
| wgrep-native, the same | 165 M (31%) | 369 M (69%) | pread64 100% (10,108 reads of 128 KiB) |

So on a source tree every tool is bound by the kernel, the copy out of the page cache and the opens and closes, three quarters of its cycles; the searcher is a quarter, and output too little to show in `strace -c`. The dense regex turns that around: the regex engine is 70% (bgrep's DFA loop takes 2.8 G cycles, rg's 4.5 G). On one large file, ripgrep maps the file and spends its time in the search; bgrep and wgrep read it and spend two thirds in the copy.

## Where wgrep loses, and whose file it is

Each a measured row of the Linux tree, one thread, native; the profile is `perf record -e cycles:u` of wgrep (its symbols are Weir's).

1. **Literal alternation** (std/regex.weir, `Lits::find`, the `L_SETS` search): `TODO|FIXME|XXX`, 2,899 M user instructions against rg's 1,740 M; `Lits::find` is 48% of wgrep's cycles. The literals are found by a set of their leading bytes, each candidate then checked, and `T`, `F` and `X` are common in C; the regex crate's Teddy filters on three bytes of every literal at once (backlog L47 items 25 and 26).
2. **Case-insensitive literal** (the same search): `-i spinlock_t`, 3,521 M against bgrep's 1,393 M; `Lits::find` 53% of cycles, its candidates every `s` and `S`.
3. **Dense regex, search set-up per call** (std/regex.weir, `Dfa::start`, `Dfa::intern`): `-c '\w+\('` matches 6,437,302 lines, so wgrep calls the search 6.4 million times. After 6e4d9fc6b, 14,720 M instructions against bgrep's 7,460 M (2,161 per matching line above the no-match run's floor, against bgrep's 1,065 and rg's 1,563; before it, 15,981 M). Profile: `find_fwd` 36%, the reverse inner search inside `shortest_match_at` 27%, `Dfa::intern` 8.7%, `Dfa::compute` 4.1%, `Lits::find` 5.8%. `Dfa::start` interns the start state on every search, a hash of its kernel and a probe of the table, though the start state for a given anchoring and look-behind byte is the same every time: a per-(anchored, flags) start cache, as the regex crate's lazy DFA keeps (`start_state_forward` reads a cached id), would take that 8.7% off each call.
4. **The x86-64 baseline** (std/regex.weir's literal searchers and std/scan.weir): the `-O` build runs 1.9–2.9× the native build's instructions on every literal-led case; ripgrep's baseline binary dispatches AVX2 at run time. Stream Cpu's `with Widest` dispatch (its decision 14070) is that fix.
5. **The open penalty** (std::fs, `src/native/rt_dev.c`'s OPENAT): in a sandbox that intercepts `openat2` only. proposed-decisions-Grep.md 14088 says how a walker holding a directory keeps `RESOLVE_BENEATH`'s guarantee with `openat`. Done at cc881090a (the section above): no `openat2` at one thread.
6. **Listing a directory** (`src/native/rt_dev.c`'s `fs_list`): `opendir` on an `openat(dirfd, ".")` re-open of the directory already open, then `fstat` and two `fcntl`s, four calls per directory more than ripgrep's `getdents64` on the descriptor it holds (23,000 calls on the Linux tree, about 4% of wgrep's system-call time by `strace -c`); and the names sorted (`qsort`), which `--files` shows as user cycles close to rg's (58 M against 86 M) but kernel cycles 1.4× (200 M against 148 M; 22 ms of it the penalty). Done at cc881090a: an `lseek` and the `getdents64`s; `--files` 33.2 M user cycles and 104.5 M kernel cycles against rg's 86.4 M and 130.5 M.

## A read buffer just past a page boundary

`std::fs` reads into a buffer the caller places; on this host (Ryzen 9 5950X, Zen 3, Linux 7.3) the kernel's copy from the page cache into a buffer whose address is 1 to 31 bytes past a page boundary (the file offset being one) runs at a tenth of the speed. `pageread.c` on a 6.9 MB file of kernel sources, cached, 64 KiB `pread`s from offset 0, best of five, cpu 14:

| buffer | page offset | GB/s |
|---|---:|---:|
| stack + 0 | 0 | 36.47 |
| stack + 1 | 1 | 3.79 |
| stack + 8 | 8 | 3.94 |
| stack + 16 | 16 | 3.91 |
| stack + 31 | 31 | 3.84 |
| stack + 32 | 32 | 37.47 |
| stack + 64 | 64 | 37.57 |
| stack + 2048 | 2048 | 38.00 |
| heap (`aligned_alloc`) + 0 | 0 | 37.11 |
| heap (`aligned_alloc`) + 16 | 16 | 3.88 |
| `mmap` + 0 | 0 | 37.16 |
| `mmap` + 16 | 16 | 3.57 |
| `malloc(1 MiB)` | 16 | 3.91 |

A `memcpy` after it, from a page-aligned chunk into a `malloc` block at page + 16, cost nothing measurable in a probe of its own. glibc places every block of 128 KiB or more at page + 16, so a large `Buf<u8>` read into directly is always the slow case. `std::fs::LineBlocks` places each read at the file offset's position in a page (decision 14086), and `read_to_end`/`read_all` now read through a page-aligned 64 KiB chunk where the chunk was a stack array wherever the frame put it (14087): a 6.9 MB file read 100 times at each of 256 stack placements, the two builds interleaved, was 227.5 ms at one placement (5.1× the 44.3 ms median) before and is never slow after (median 43.9 ms).

## The run of 2026-12-11

- host: AMD Ryzen 9 5950X 16-Core Processor, Linux 7.3.7-2-cachyos; one-minute load 5.48 at the start
- cpus: one-thread runs on cpu 14 with their output counted on cpu 15; many-thread runs on cpus 14,15,30,31, wgrep with `-j 4`
- weir: `/home/fbernier/code/weir-Grep/target/release/weir` (weir 0.1.0), commit 2c439f1bb; wgrep built `-O` and `-O --target-cpu native`
- ripgrep: `/var/tmp/r14010/Grep/rg16/rg`, ripgrep 16.0.0 (rev 669cb4c755), simd(compile):+SSE2,-SSSE3,-AVX2
- bgrep: `/var/tmp/r14010/Grep/bgrep-v3/bgrep`, bgrep 0.1.6, sha256 f21811a7ea5bdc4d…
- GNU grep: `/usr/bin/grep`, grep (GNU grep) 3.12-modified, locale `C.UTF-8`
- hyperfine 2.0.0; perf version 7.3.7-1; cc (GCC) 16.2.1 20261122
- corpora: Linux 6.12.0 (86618 files, 1476500559 bytes); this repository at 2c439f1bb (11843 files, 58202519 bytes); `linux-c.txt` 1324643212 bytes; `rust-src.txt` 7384531 bytes
- every tool searches every file: rg and bgrep with `--no-ignore --hidden`; output piped to `wc -c`; warm page cache

### Opening every file and directory of the Linux tree

`opens.c`: the call the other tools open a path with, and std::fs's; the median of three runs, one thread on cpu 14, 4 on cpus 14,15,30,31.

| call | threads | paths | wall ms | cpu ms | voluntary context switches |
|---|---:|---:|---:|---:|---:|
| `openat` | 1 | 92375 | 89.1 | 88.8 | 1 |
| `openat2-beneath` | 1 | 92375 | 440.1 | 180.9 | 92376 |
| `openat` | 4 | 92375 | 34.3 | 136.6 | 1 |
| `openat2-beneath` | 4 | 92375 | 251.0 | 414.2 | 92377 |

Open penalty: 3.80 µs an open at one thread, 2.34 µs at 4 (wall, `openat2` less `openat`, over 92375 paths).

### linux (`.` in `/var/tmp/r14010/Grep/corpora/linux`)

One thread (`-j1`, GNU grep has one): perf stat counts, medians of 3 runs (millions; context switches); peak RSS, the median over the wall-time runs; wall ms, the median of 15 runs (5 rounds of 3, the tools interleaved) and their spread, (max − min) / median; for wgrep, its open penalty (92376 opens) and the wall time less it.

| case | tool | instructions:u M | cycles:u M | cycles:k M | context switches | peak RSS MiB | wall ms | open penalty ms | wall less penalty ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | rg | 987.2 | 415.2 | 1194.9 | 3 | 7.6 | 345.7 ±6% | — | — |
| literal | bgrep | 779.0 | 350.6 | 1093.1 | 24 | 5.1 | 315.3 ±6% | — | — |
| literal | grep | 4798.3 | 5100.9 | 1115.0 | 22 | 3.8 | 1366.6 ±2% | — | — |
| literal | wgrep | 1560.7 | 535.3 | 1882.3 | 92384 | 3.8 | 697.6 ±38% | 351 | 346.8 |
| literal | wgrep-native | 821.1 | 406.7 | 1981.9 | 92384 | 3.8 | 722.6 ±37% | 351 | 371.8 |
| rare | rg | 1250.6 | 417.2 | 1235.3 | 10 | 7.6 | 367.5 ±10% | — | — |
| rare | bgrep | 701.2 | 331.0 | 1111.1 | 8 | 5.1 | 315.6 ±21% | — | — |
| rare | grep | 743.8 | 679.3 | 1140.9 | 10 | 3.8 | 397.9 ±10% | — | — |
| rare | wgrep | 1549.1 | 532.5 | 1731.5 | 92382 | 3.8 | 739.3 ±26% | 351 | 388.5 |
| rare | wgrep-native | 810.8 | 387.9 | 1734.9 | 92377 | 3.8 | 716.4 ±33% | 351 | 365.6 |
| no-match | rg | 1250.2 | 397.9 | 1215.4 | 9 | 7.6 | 377.6 ±14% | — | — |
| no-match | bgrep | 607.1 | 304.3 | 1172.5 | 9 | 5.1 | 306.3 ±12% | — | — |
| no-match | grep | 1140.4 | 1003.1 | 1147.0 | 12 | 3.8 | 474.7 ±10% | — | — |
| no-match | wgrep | 1545.4 | 527.2 | 1883.2 | 92377 | 3.8 | 732.3 ±14% | 351 | 381.5 |
| no-match | wgrep-native | 807.3 | 376.8 | 1758.1 | 92378 | 3.8 | 675.1 ±20% | 351 | 324.3 |
| count | rg | 995.5 | 421.9 | 1304.6 | 7 | 7.6 | 374.9 ±11% | — | — |
| count | bgrep | 826.0 | 373.0 | 1089.9 | 7 | 5.1 | 329.9 ±12% | — | — |
| count | grep | 4853.0 | 5130.0 | 1199.2 | 20 | 3.8 | 1412.1 ±4% | — | — |
| count | wgrep | 1560.0 | 504.8 | 1798.8 | 92379 | 3.8 | 771.2 ±31% | 351 | 420.4 |
| count | wgrep-native | 820.3 | 379.4 | 1757.2 | 92378 | 3.8 | 741.2 ±28% | 351 | 390.4 |
| files-with-matches | rg | 974.4 | 403.1 | 1253.8 | 7 | 7.6 | 373.8 ±14% | — | — |
| files-with-matches | bgrep | 895.6 | 406.4 | 1070.1 | 12 | 5.0 | 331.7 ±17% | — | — |
| files-with-matches | grep | 4652.6 | 4917.4 | 1133.8 | 17 | 3.8 | 1329.3 ±8% | — | — |
| files-with-matches | wgrep | 1528.3 | 507.1 | 1715.6 | 92378 | 3.8 | 770.1 ±33% | 351 | 419.3 |
| files-with-matches | wgrep-native | 803.8 | 377.8 | 1782.0 | 92379 | 3.8 | 694.1 ±32% | 351 | 343.3 |
| alternation | rg | 1739.5 | 602.9 | 1251.4 | 3 | 7.9 | 439.4 ±13% | — | — |
| alternation | bgrep | 1967.6 | 659.9 | 1325.2 | 34 | 5.3 | 418.1 ±18% | — | — |
| alternation | grep | 10967.2 | 4133.3 | 1234.5 | 14 | 3.8 | 1213.7 ±9% | — | — |
| alternation | wgrep | 8562.8 | 2071.1 | 1866.1 | 92395 | 3.8 | 1102.0 ±18% | 351 | 751.2 |
| alternation | wgrep-native | 2899.3 | 781.1 | 1838.9 | 92386 | 3.8 | 791.6 ±25% | 351 | 440.8 |
| case-insensitive | rg | 2310.1 | 761.1 | 1558.2 | 28 | 7.9 | 484.7 ±14% | — | — |
| case-insensitive | bgrep | 1392.8 | 487.6 | 1264.8 | 26 | 5.2 | 377.5 ±17% | — | — |
| case-insensitive | grep | 13132.7 | 5877.9 | 1483.1 | 74 | 3.8 | 1676.2 ±6% | — | — |
| case-insensitive | wgrep | 9859.5 | 2238.2 | 1940.3 | 92391 | 3.8 | 1140.8 ±7% | 351 | 790.0 |
| case-insensitive | wgrep-native | 3520.8 | 917.1 | 1813.1 | 92388 | 3.8 | 808.7 ±8% | 351 | 457.9 |
| regex | rg | 1361.7 | 470.5 | 1258.3 | 6 | 7.9 | 440.8 ±23% | — | — |
| regex | bgrep | 753.4 | 335.5 | 1108.5 | 36 | 5.6 | 368.9 ±23% | — | — |
| regex | grep | 1738.4 | 1309.2 | 1105.4 | 10 | 3.8 | 586.6 ±15% | — | — |
| regex | wgrep | 1600.6 | 528.8 | 1683.5 | 92379 | 3.8 | 738.2 ±10% | 351 | 387.4 |
| regex | wgrep-native | 860.6 | 404.5 | 1704.8 | 92379 | 3.8 | 732.5 ±8% | 351 | 381.6 |
| regex-dense | rg | 11309.3 | 4459.4 | 1530.6 | 15 | 7.9 | 1322.5 ±4% | — | — |
| regex-dense | bgrep | 7459.5 | 2785.5 | 1054.7 | 51 | 5.6 | 855.0 ±3% | — | — |
| regex-dense | grep | 266601.9 | 63848.1 | 1262.3 | 124 | 3.8 | 14563.3 ±1% | — | — |
| regex-dense | wgrep | 15254.4 | 5497.6 | 1916.4 | 92397 | 3.8 | 1805.6 ±8% | 411 | 1394.9 |
| regex-dense | wgrep-native | 14720.3 | 5359.5 | 1977.3 | 92392 | 3.8 | 1773.1 ±22% | 411 | 1362.4 |
| files | rg | 172.9 | 86.3 | 148.0 | 9 | 7.1 | 54.2 ±3% | — | — |
| files | bgrep | 172.4 | 58.5 | 131.9 | 54 | 4.8 | 44.9 ±5% | — | — |
| files | wgrep | 116.4 | 58.8 | 196.6 | 5763 | 3.8 | 70.8 ±16% | 22 | 49.0 |
| files | wgrep-native | 113.3 | 58.1 | 200.4 | 5763 | 3.8 | 73.5 ±19% | 22 | 51.6 |

4 threads (rg and bgrep by default, wgrep `-j 4`) on cpus 14,15,30,31: wall ms as above; wgrep-native's open penalty; `ratio` is wgrep-native over the faster of rg and bgrep, as measured and less the penalty.

| case | rg | bgrep | wgrep | wgrep-native | open penalty ms | ratio | ratio less penalty |
|---|---:|---:|---:|---:|---:|---:|---:|
| literal | 146.2 ±9% | 122.9 ±5% | 248.0 ±20% | 236.0 ±35% | 217 | 1.92 | 0.16 |
| rare | 146.2 ±13% | 129.0 ±15% | 260.4 ±25% | 236.0 ±24% | 217 | 1.83 | 0.15 |
| no-match | 163.5 ±11% | 145.9 ±21% | 261.2 ±10% | 247.7 ±4% | 217 | 1.70 | 0.21 |
| count | 161.1 ±12% | 140.9 ±10% | 257.4 ±24% | 259.3 ±17% | 217 | 1.84 | 0.30 |
| files-with-matches | 161.5 ±15% | 146.7 ±26% | 248.9 ±14% | 241.2 ±18% | 217 | 1.64 | 0.17 |
| alternation | 168.9 ±10% | 159.2 ±10% | 420.4 ±9% | 292.6 ±19% | 217 | 1.84 | 0.48 |
| case-insensitive | 190.1 ±17% | 156.2 ±24% | 449.6 ±8% | 302.2 ±20% | 217 | 1.93 | 0.55 |
| regex | 174.7 ±8% | 140.1 ±10% | 264.9 ±5% | 254.7 ±8% | 217 | 1.82 | 0.27 |
| regex-dense | 490.4 ±3% | 297.5 ±2% | 598.0 ±6% | 583.7 ±8% | 217 | 1.96 | 1.23 |
| files | 36.2 ±7% | 19.1 ±4% | 33.1 ±10% | 32.9 ±13% | 13 | 1.72 | 1.01 |

Output, sorted, against ripgrep's (sha256, first 12 digits; lines).

| case | rg | lines | others |
|---|---|---:|---|
| literal | e1a45edc0e6a | 11497 | all the same |
| rare | 8b9142cd176c | 28 | all the same |
| no-match | e3b0c44298fc | 0 | all the same |
| count | 8bb2744ca574 | 2213 | all the same |
| files-with-matches | 35ab1fd5a46a | 2213 | all the same |
| alternation | 4c7537b31e0c | 21588 | all the same |
| case-insensitive | 36400f311111 | 6739 | all the same |
| regex | d80361e16d18 | 19180 | all the same |
| regex-dense | 0fec6da2bb2b | 61375 | all the same |
| files | a7292e7f571b | 86618 | all the same |

### weir (`.` in `/var/tmp/r14010/Grep/run/corpora/weir`)

One thread (`-j1`, GNU grep has one): perf stat counts, medians of 3 runs (millions; context switches); peak RSS, the median over the wall-time runs; wall ms, the median of 15 runs (5 rounds of 3, the tools interleaved) and their spread, (max − min) / median; for wgrep, its open penalty (12083 opens) and the wall time less it.

| case | tool | instructions:u M | cycles:u M | cycles:k M | context switches | peak RSS MiB | wall ms | open penalty ms | wall less penalty ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | rg | 127.0 | 65.4 | 131.7 | 6 | 7.6 | 47.3 ±4% | — | — |
| literal | bgrep | 86.1 | 41.1 | 118.3 | 70 | 5.1 | 38.6 ±7% | — | — |
| literal | grep | 235.2 | 288.6 | 123.1 | 5 | 4.0 | 94.9 ±3% | — | — |
| literal | wgrep | 135.3 | 62.1 | 221.4 | 12097 | 3.8 | 87.9 ±17% | 46 | 42.1 |
| literal | wgrep-native | 102.2 | 57.2 | 225.5 | 12097 | 3.8 | 87.6 ±12% | 46 | 41.7 |
| rare | rg | 88.2 | 40.6 | 129.2 | 3 | 7.6 | 39.9 ±9% | — | — |
| rare | bgrep | 59.4 | 29.8 | 111.7 | 2 | 5.3 | 34.1 ±5% | — | — |
| rare | grep | 76.1 | 71.6 | 116.9 | 3 | 4.0 | 44.7 ±5% | — | — |
| rare | wgrep | 113.6 | 51.5 | 220.1 | 12085 | 3.8 | 87.5 ±15% | 46 | 41.6 |
| rare | wgrep-native | 82.7 | 44.9 | 222.3 | 12085 | 3.8 | 85.0 ±15% | 46 | 39.1 |
| no-match | rg | 87.8 | 40.1 | 133.3 | 1 | 7.6 | 39.9 ±8% | — | — |
| no-match | bgrep | 56.5 | 28.9 | 113.9 | 2 | 5.1 | 33.5 ±8% | — | — |
| no-match | grep | 59.6 | 48.9 | 122.6 | 3 | 4.0 | 38.9 ±7% | — | — |
| no-match | wgrep | 113.3 | 50.3 | 225.7 | 12085 | 3.8 | 86.3 ±21% | 46 | 40.5 |
| no-match | wgrep-native | 82.4 | 44.9 | 226.2 | 12084 | 3.8 | 83.4 ±11% | 46 | 37.5 |
| count | rg | 171.7 | 88.2 | 178.6 | 4 | 7.6 | 60.2 ±14% | — | — |
| count | bgrep | 84.3 | 43.2 | 111.0 | 12 | 5.4 | 35.8 ±20% | — | — |
| count | grep | 218.4 | 280.4 | 117.7 | 8 | 4.2 | 90.4 ±8% | — | — |
| count | wgrep | 131.9 | 60.8 | 217.9 | 12086 | 3.8 | 88.7 ±24% | 46 | 42.8 |
| count | wgrep-native | 98.7 | 55.4 | 213.0 | 12085 | 3.8 | 93.3 ±26% | 46 | 47.4 |
| files-with-matches | rg | 133.2 | 68.8 | 164.6 | 4 | 7.6 | 54.1 ±4% | — | — |
| files-with-matches | bgrep | 66.5 | 31.0 | 95.0 | 8 | 5.2 | 29.8 ±5% | — | — |
| files-with-matches | grep | 83.3 | 107.4 | 103.8 | 4 | 3.8 | 48.6 ±5% | — | — |
| files-with-matches | wgrep | 82.7 | 43.5 | 203.5 | 12090 | 3.8 | 79.4 ±35% | 46 | 33.5 |
| files-with-matches | wgrep-native | 66.9 | 41.1 | 209.4 | 12085 | 3.8 | 74.1 ±23% | 46 | 28.2 |
| alternation | rg | 106.3 | 45.4 | 128.2 | 2 | 7.9 | 40.4 ±7% | — | — |
| alternation | bgrep | 106.5 | 40.8 | 109.4 | 2 | 5.2 | 35.1 ±11% | — | — |
| alternation | grep | 427.7 | 137.3 | 113.7 | 2 | 4.0 | 56.9 ±6% | — | — |
| alternation | wgrep | 389.8 | 112.6 | 218.1 | 12084 | 3.8 | 96.3 ±18% | 46 | 50.4 |
| alternation | wgrep-native | 165.2 | 60.7 | 220.0 | 12085 | 3.8 | 81.9 ±26% | 46 | 36.1 |
| case-insensitive | rg | 163.6 | 73.4 | 153.4 | 2 | 7.9 | 47.1 ±4% | — | — |
| case-insensitive | bgrep | 90.6 | 40.5 | 131.3 | 49 | 5.3 | 36.3 ±127% | — | — |
| case-insensitive | grep | 443.6 | 177.0 | 140.6 | 3 | 4.3 | 67.8 ±27% | — | — |
| case-insensitive | wgrep | 403.5 | 124.9 | 234.4 | 12111 | 3.8 | 99.5 ±13% | 46 | 53.6 |
| case-insensitive | wgrep-native | 209.7 | 78.5 | 244.7 | 12111 | 3.8 | 87.4 ±9% | 46 | 41.5 |
| regex | rg | 151.8 | 60.3 | 136.1 | 3 | 10.3 | 46.9 ±8% | — | — |
| regex | bgrep | 64.7 | 32.6 | 111.5 | 3 | 5.6 | 35.7 ±13% | — | — |
| regex | grep | 157.8 | 119.4 | 121.6 | 6 | 4.2 | 57.9 ±12% | — | — |
| regex | wgrep | 122.0 | 54.5 | 220.1 | 12085 | 4.0 | 85.5 ±6% | 46 | 39.6 |
| regex | wgrep-native | 90.7 | 50.0 | 230.7 | 12087 | 4.0 | 83.7 ±4% | 46 | 37.8 |
| regex-dense | rg | 726.9 | 304.1 | 180.5 | 8 | 10.3 | 107.5 ±9% | — | — |
| regex-dense | bgrep | 546.4 | 206.9 | 109.8 | 15 | 5.6 | 71.0 ±9% | — | — |
| regex-dense | grep | 21803.5 | 5227.9 | 131.1 | 20 | 4.4 | 1203.7 ±1% | — | — |
| regex-dense | wgrep | 848.0 | 309.4 | 205.7 | 12085 | 4.0 | 142.7 ±25% | 54 | 88.9 |
| regex-dense | wgrep-native | 827.3 | 304.5 | 206.3 | 12086 | 4.0 | 132.7 ±26% | 54 | 79.0 |
| files | rg | 28.0 | 12.9 | 14.7 | 1 | 7.1 | 7.4 ±8% | — | — |
| files | bgrep | 23.1 | 7.6 | 11.5 | 9 | 5.1 | 5.6 ±51% | — | — |
| files | wgrep | 36.9 | 16.8 | 33.0 | 242 | 3.8 | 13.0 ±5% | 1 | 12.1 |
| files | wgrep-native | 36.2 | 16.6 | 32.0 | 242 | 3.8 | 13.0 ±12% | 1 | 12.1 |

4 threads (rg and bgrep by default, wgrep `-j 4`) on cpus 14,15,30,31: wall ms as above; wgrep-native's open penalty; `ratio` is wgrep-native over the faster of rg and bgrep, as measured and less the penalty.

| case | rg | bgrep | wgrep | wgrep-native | open penalty ms | ratio | ratio less penalty |
|---|---:|---:|---:|---:|---:|---:|---:|
| literal | 29.0 ±11% | 17.3 ±14% | 46.1 ±26% | 50.9 ±22% | 28 | 2.94 | 1.31 |
| rare | 20.3 ±12% | 15.2 ±10% | 45.9 ±26% | 47.3 ±29% | 28 | 3.11 | 1.25 |
| no-match | 21.1 ±13% | 15.9 ±12% | 45.7 ±28% | 46.8 ±16% | 28 | 2.93 | 1.16 |
| count | 34.9 ±6% | 16.2 ±6% | 42.9 ±47% | 44.6 ±47% | 28 | 2.75 | 1.00 |
| files-with-matches | 32.8 ±6% | 13.3 ±6% | 38.6 ±51% | 38.4 ±53% | 28 | 2.88 | 0.76 |
| alternation | 21.0 ±8% | 16.1 ±13% | 45.8 ±13% | 46.4 ±32% | 28 | 2.88 | 1.12 |
| case-insensitive | 26.0 ±9% | 16.7 ±15% | 49.4 ±19% | 46.0 ±20% | 28 | 2.75 | 1.06 |
| regex | 25.6 ±13% | 16.1 ±7% | 45.7 ±21% | 45.9 ±13% | 28 | 2.84 | 1.09 |
| regex-dense | 51.7 ±9% | 28.1 ±19% | 50.6 ±25% | 51.6 ±14% | 28 | 1.83 | 0.82 |
| files | 7.6 ±19% | 3.8 ±13% | 8.2 ±17% | 8.2 ±20% | 1 | 2.16 | 2.01 |

Output, sorted, against ripgrep's (sha256, first 12 digits; lines).

| case | rg | lines | others |
|---|---|---:|---|
| literal | 10da4962b1e6 | 51123 | all the same |
| rare | 641d7cbc14bb | 394 | all the same |
| no-match | 0af85a8f8e18 | 2 | all the same |
| count | 468ed3d9629e | 11323 | all the same |
| files-with-matches | cea16f5acca0 | 11323 | all the same |
| alternation | 0b4bac304569 | 21 | all the same |
| case-insensitive | 6983496205dd | 21230 | all the same |
| regex | 9bc4d1edd96b | 1453 | all the same |
| regex-dense | db0d4dc12d4f | 11194 | all the same |
| files | 218380054a30 | 11843 | all the same |

### big (`linux-c.txt` in `/var/tmp/r14010/Grep/run/corpora/files`)

One thread (`-j1`, GNU grep has one): perf stat counts, medians of 3 runs (millions; context switches); peak RSS, the median over the wall-time runs; wall ms, the median of 15 runs (5 rounds of 3, the tools interleaved) and their spread, (max − min) / median; for wgrep, its open penalty (2 opens) and the wall time less it.

| case | tool | instructions:u M | cycles:u M | cycles:k M | context switches | peak RSS MiB | wall ms | open penalty ms | wall less penalty ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | rg | 425.6 | 310.7 | 162.3 | 7 | 1270.9 | 153.3 ±36% | — | — |
| literal | bgrep | 369.8 | 142.4 | 404.5 | 12 | 5.0 | 160.1 ±29% | — | — |
| literal | grep | 4199.3 | 4411.4 | 421.0 | 5 | 3.8 | 1139.3 ±3% | — | — |
| literal | wgrep | 1155.9 | 278.9 | 372.0 | 17 | 3.8 | 159.1 ±29% | 0 | 159.1 |
| literal | wgrep-native | 501.0 | 164.5 | 369.3 | 16 | 3.8 | 162.6 ±26% | 0 | 162.6 |
| rare | rg | 665.0 | 363.0 | 165.9 | 5 | 1270.9 | 110.5 ±22% | — | — |
| rare | bgrep | 353.8 | 140.2 | 421.6 | 4 | 5.0 | 120.4 ±17% | — | — |
| rare | grep | 570.6 | 536.4 | 411.3 | 7 | 3.8 | 209.9 ±16% | — | — |
| rare | wgrep | 1146.8 | 274.3 | 424.8 | 4 | 3.8 | 152.8 ±22% | 0 | 152.8 |
| rare | wgrep-native | 492.8 | 162.3 | 452.1 | 6 | 3.8 | 126.8 ±36% | 0 | 126.8 |
| no-match | rg | 664.2 | 355.5 | 162.0 | 6 | 1270.9 | 116.8 ±37% | — | — |
| no-match | bgrep | 280.4 | 122.4 | 470.1 | 7 | 5.0 | 122.4 ±25% | — | — |
| no-match | grep | 878.7 | 780.0 | 421.2 | 6 | 3.8 | 269.7 ±16% | — | — |
| no-match | wgrep | 1142.7 | 271.4 | 394.7 | 9 | 3.8 | 151.2 ±15% | 0 | 151.2 |
| no-match | wgrep-native | 489.2 | 157.2 | 396.2 | 4 | 3.8 | 121.6 ±15% | 0 | 121.6 |
| count | rg | 422.4 | 524.9 | 243.9 | 1 | 1270.9 | 163.3 ±46% | — | — |
| count | bgrep | 233.0 | 100.3 | 607.6 | 3 | 5.1 | 154.6 ±40% | — | — |
| count | grep | 4195.9 | 4409.7 | 643.8 | 9 | 3.8 | 1172.5 ±9% | — | — |
| count | wgrep | 1155.3 | 299.8 | 551.5 | 4 | 3.8 | 206.9 ±16% | 0 | 206.9 |
| count | wgrep-native | 500.3 | 171.7 | 529.2 | 5 | 3.8 | 176.0 ±17% | 0 | 176.0 |
| alternation | rg | 1098.3 | 679.1 | 247.4 | 2 | 1270.9 | 195.9 ±15% | — | — |
| alternation | bgrep | 1480.1 | 410.8 | 604.8 | 17 | 5.2 | 237.0 ±8% | — | — |
| alternation | grep | 9716.8 | 3615.8 | 687.2 | 7 | 3.8 | 1013.6 ±2% | — | — |
| alternation | wgrep | 7426.4 | 1627.5 | 628.3 | 20 | 3.8 | 530.5 ±3% | 0 | 530.5 |
| alternation | wgrep-native | 2354.8 | 472.9 | 659.5 | 19 | 3.8 | 243.3 ±9% | 0 | 243.3 |
| case-insensitive | rg | 1609.7 | 710.8 | 205.0 | 2 | 1270.9 | 233.1 ±24% | — | — |
| case-insensitive | bgrep | 860.7 | 251.1 | 558.5 | 7 | 5.1 | 196.3 ±13% | — | — |
| case-insensitive | grep | 12335.9 | 5452.4 | 607.9 | 11 | 3.8 | 1452.8 ±5% | — | — |
| case-insensitive | wgrep | 8566.1 | 1786.0 | 593.1 | 9 | 3.8 | 567.7 ±5% | 0 | 567.7 |
| case-insensitive | wgrep-native | 2888.9 | 579.8 | 603.5 | 9 | 3.8 | 274.4 ±14% | 0 | 274.4 |
| regex | rg | 768.3 | 488.6 | 197.5 | 2 | 1271.1 | 171.8 ±21% | — | — |
| regex | bgrep | 409.6 | 167.7 | 546.8 | 19 | 5.6 | 175.3 ±16% | — | — |
| regex | grep | 1530.9 | 1157.9 | 573.8 | 4 | 3.8 | 416.8 ±7% | — | — |
| regex | wgrep | 1192.0 | 324.4 | 583.1 | 22 | 4.2 | 210.9 ±12% | 0 | 210.9 |
| regex | wgrep-native | 536.6 | 191.0 | 564.1 | 21 | 4.2 | 181.2 ±16% | 0 | 181.2 |
| regex-dense | rg | 10693.3 | 4239.0 | 157.1 | 15 | 1271.1 | 984.3 ±3% | — | — |
| regex-dense | bgrep | 6779.3 | 2458.9 | 363.5 | 11 | 5.4 | 630.2 ±2% | — | — |
| regex-dense | grep | 245367.3 | 58803.5 | 471.9 | 117 | 3.8 | 13307.6 ±4% | — | — |
| regex-dense | wgrep | 13666.6 | 4814.2 | 341.4 | 21 | 3.8 | 1151.5 ±2% | 0 | 1151.5 |
| regex-dense | wgrep-native | 13205.1 | 4674.1 | 341.0 | 21 | 3.8 | 1122.1 ±2% | 0 | 1122.1 |

Output, sorted, against ripgrep's (sha256, first 12 digits; lines).

| case | rg | lines | others |
|---|---|---:|---|
| literal | 43ab5d358757 | 10466 | all the same |
| rare | d50afa5d714b | 28 | all the same |
| no-match | e3b0c44298fc | 0 | all the same |
| count | 5529a65309ea | 1 | all the same |
| alternation | 70198fb59a09 | 19076 | all the same |
| case-insensitive | 05a6bccd20dd | 6566 | all the same |
| regex | 9ac11b598721 | 19093 | all the same |
| regex-dense | be9eea4116b8 | 1 | all the same |

### rust-src (`rust-src.txt` in `/var/tmp/r14010/Grep/run/corpora/files`)

One thread (`-j1`, GNU grep has one): perf stat counts, medians of 3 runs (millions; context switches); peak RSS, the median over the wall-time runs; wall ms, the median of 15 runs (5 rounds of 3, the tools interleaved) and their spread, (max − min) / median; for wgrep, its open penalty (2 opens) and the wall time less it.

| case | tool | instructions:u M | cycles:u M | cycles:k M | context switches | peak RSS MiB | wall ms | open penalty ms | wall less penalty ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | rg | 14.0 | 6.8 | 3.2 | 0 | 14.6 | 2.6 ±19% | — | — |
| literal | bgrep | 6.8 | 3.4 | 4.5 | 7 | 5.0 | 2.2 ±28% | — | — |
| literal | grep | 31.1 | 36.3 | 4.9 | 2 | 3.8 | 9.6 ±4% | — | — |
| literal | wgrep | 11.1 | 4.2 | 4.5 | 9 | 3.8 | 2.4 ±17% | 0 | 2.4 |
| literal | wgrep-native | 6.9 | 3.4 | 4.5 | 9 | 3.8 | 2.2 ±24% | 0 | 2.2 |
| rare | rg | 5.6 | 2.9 | 3.0 | 0 | 14.6 | 1.6 ±38% | — | — |
| rare | bgrep | 2.6 | 1.5 | 4.1 | 0 | 5.0 | 1.6 ±40% | — | — |
| rare | grep | 9.7 | 10.0 | 4.3 | 0 | 3.8 | 3.5 ±15% | — | — |
| rare | wgrep | 6.7 | 2.0 | 3.6 | 2 | 3.8 | 1.7 ±32% | 0 | 1.7 |
| rare | wgrep-native | 3.1 | 1.3 | 3.5 | 2 | 3.8 | 1.5 ±39% | 0 | 1.5 |
| no-match | rg | 5.5 | 3.0 | 3.0 | 0 | 14.6 | 1.7 ±35% | — | — |
| no-match | bgrep | 2.3 | 1.4 | 4.0 | 0 | 5.0 | 1.7 ±618% | — | — |
| no-match | grep | 5.2 | 4.4 | 4.3 | 0 | 3.8 | 2.3 ±21% | — | — |
| no-match | wgrep | 6.7 | 1.9 | 3.6 | 2 | 3.8 | 1.6 ±32% | 0 | 1.6 |
| no-match | wgrep-native | 3.0 | 1.3 | 3.6 | 2 | 3.8 | 1.5 ±50% | 0 | 1.5 |
| count | rg | 10.3 | 4.7 | 2.9 | 0 | 14.6 | 2.2 ±23% | — | — |
| count | bgrep | 3.4 | 2.5 | 4.0 | 0 | 5.0 | 1.9 ±36% | — | — |
| count | grep | 27.2 | 34.3 | 4.3 | 2 | 3.8 | 9.0 ±7% | — | — |
| count | wgrep | 10.4 | 3.7 | 3.6 | 2 | 3.8 | 2.1 ±19% | 0 | 2.1 |
| count | wgrep-native | 6.1 | 2.9 | 3.6 | 2 | 3.8 | 1.8 ±31% | 0 | 1.8 |
| alternation | rg | 8.3 | 3.7 | 3.1 | 0 | 14.6 | 2.0 ±29% | — | — |
| alternation | bgrep | 9.0 | 3.1 | 3.9 | 0 | 5.3 | 2.0 ±34% | — | — |
| alternation | grep | 54.6 | 19.5 | 4.3 | 0 | 3.8 | 5.8 ±10% | — | — |
| alternation | wgrep | 41.8 | 9.5 | 3.7 | 2 | 3.8 | 3.5 ±12% | 0 | 3.4 |
| alternation | wgrep-native | 13.5 | 3.1 | 3.7 | 2 | 3.8 | 1.9 ±40% | 0 | 1.9 |
| case-insensitive | rg | 15.8 | 6.3 | 3.0 | 0 | 14.6 | 2.6 ±19% | — | — |
| case-insensitive | bgrep | 7.8 | 3.4 | 4.2 | 2 | 5.1 | 2.2 ±22% | — | — |
| case-insensitive | grep | 58.9 | 30.1 | 4.4 | 2 | 3.8 | 8.2 ±5% | — | — |
| case-insensitive | wgrep | 49.8 | 12.4 | 3.9 | 4 | 3.8 | 4.2 ±12% | 0 | 4.2 |
| case-insensitive | wgrep-native | 23.3 | 6.0 | 3.9 | 4 | 3.8 | 2.7 ±23% | 0 | 2.7 |
| regex | rg | 65.3 | 19.0 | 3.1 | 1 | 14.9 | 5.5 ±8% | — | — |
| regex | bgrep | 5.4 | 2.5 | 3.9 | 0 | 5.6 | 1.9 ±34% | — | — |
| regex | grep | 15.8 | 14.1 | 4.0 | 1 | 3.8 | 4.5 ±10% | — | — |
| regex | wgrep | 10.7 | 3.4 | 3.8 | 2 | 3.8 | 2.1 ±30% | 0 | 2.1 |
| regex | wgrep-native | 6.9 | 2.8 | 3.9 | 2 | 3.8 | 2.0 ±30% | 0 | 2.0 |
| regex-dense | rg | 146.9 | 49.5 | 3.1 | 2 | 14.9 | 12.1 ±3% | — | — |
| regex-dense | bgrep | 77.1 | 28.5 | 4.1 | 2 | 5.4 | 7.5 ±4% | — | — |
| regex-dense | grep | 1873.9 | 456.2 | 5.2 | 4 | 3.8 | 102.8 ±2% | — | — |
| regex-dense | wgrep | 102.1 | 34.5 | 3.9 | 3 | 3.8 | 8.8 ±3% | 0 | 8.8 |
| regex-dense | wgrep-native | 99.5 | 33.6 | 3.7 | 4 | 3.8 | 8.6 ±4% | 0 | 8.6 |

Output, sorted, against ripgrep's (sha256, first 12 digits; lines).

| case | rg | lines | others |
|---|---|---:|---|
| literal | d86216bdd5db | 12112 | all the same |
| rare | 0b4f6ba2d6d7 | 23 | all the same |
| no-match | e3b0c44298fc | 0 | all the same |
| count | 7f4832dfe320 | 1 | all the same |
| alternation | e00704233f5c | 295 | all the same |
| case-insensitive | 899d47ebfbb4 | 3331 | all the same |
| regex | dff3c96c9620 | 54 | all the same |
| regex-dense | 2cc4ab14f751 | 1 | all the same |

### Binaries

| program | bytes |
|---|---:|
| wgrep, baseline | 619200 |
| wgrep, native | 606912 |
| rg | 5220648 |
| bgrep | 3120136 |
