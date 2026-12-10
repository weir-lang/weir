# bench/tree results

What the numbers mean and the gaps behind them: docs/research/tree-spike.md. The method: bench/tree/README.md.

## 2026-11-21, round r9200 (loaded host)

Branch r9200-treespike at 68d3ed8d6 (`weir` built from it: no `src/` change since 03f05e3e7), `taskset -c 2,18 env OUT=$TMPDIR/full2 bench/tree/run.sh`: 2^20 and 2^24 keys, 1 000 000 operations a class, the minimum of 3 runs a cell, every binary pinned to CPU 2. AMD Ryzen 9 5950X (`performance` governor), Linux 7.3.5, clang 23.1.5, rustc 1.101.0-nightly 3e92e1a2d. bbtree at 945c5b0d6. The host's one-minute load was 45–48 throughout (other streams' builds and suites, one of them on CPU 18, the SMT sibling of CPU 2, which shares its L1d): instructions and branch misses are a measurement; L1d misses repeat to about ±10% between passes (compare 2^20 uniform get here, 21.4–27.8, with the variants pass below); cycles are not a measurement (rule 32) and are printed for completeness. Every binary printed the same checksum in every cell, and the randomized test passed on the four Weir binaries.

Columns: `w-safe` tree_safe.weir, `w-fast` fast/tree_fast.weir (`weir build -O`; `-native` adds `--target-cpu native`), `r-twin` rust/src/bin/tree.rs (`-native`: `RUSTFLAGS=-C target-cpu=native`), `r-btreemap` `std::collections::BTreeMap`, `r-bbtree` bbtree's `unsync::BBTreeMap`. Per operation: bulk load per key, the others per operation.

### instructions per operation

| keys | dist | op | w-safe | w-fast | w-safe-native | w-fast-native | r-twin | r-twin-native | r-btreemap | r-bbtree |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | seq | load | 10.0 | 6.5 | 7.8 | 4.2 | 8.7 | 7.3 | 71.5 | 120.5 |
| 2^20 | seq | get | 607.0 | 1105.0 | 262.0 | 199.0 | 602.0 | 264.0 | 353.9 | 538.5 |
| 2^20 | seq | insert | 854.6 | 1594.8 | 438.7 | 396.9 | 828.4 | 424.0 | 472.3 | 665.6 |
| 2^20 | seq | scan100 | 1020.4 | 2034.6 | 791.9 | 635.7 | 951.9 | 677.9 | 1950.0 | 2385.0 |
| 2^20 | seq | zipf mix | 775.6 | 1425.2 | 366.8 | 286.9 | 765.5 | 364.6 | 383.8 | 635.8 |
| 2^20 | uniform | load | 10.0 | 6.5 | 7.8 | 4.2 | 8.7 | 7.3 | 71.5 | 120.4 |
| 2^20 | uniform | get | 607.0 | 1105.0 | 262.0 | 199.0 | 602.0 | 264.0 | 353.9 | 542.0 |
| 2^20 | uniform | insert | 854.5 | 1594.6 | 438.6 | 396.8 | 828.4 | 423.9 | 472.7 | 677.2 |
| 2^20 | uniform | scan100 | 1020.3 | 2034.3 | 791.9 | 635.6 | 951.9 | 677.8 | 1949.9 | 2388.0 |
| 2^20 | uniform | zipf mix | 775.5 | 1425.1 | 366.7 | 286.8 | 765.5 | 364.5 | 383.5 | 642.8 |
| 2^24 | seq | load | 10.0 | 6.5 | 7.8 | 4.2 | 8.7 | 7.3 | 71.5 | 121.1 |
| 2^24 | seq | get | 714.0 | 1329.0 | 309.0 | 233.0 | 706.6 | 310.0 | 424.5 | 661.1 |
| 2^24 | seq | insert | 1055.2 | 1789.2 | 611.8 | 482.1 | 977.1 | 559.8 | 956.4 | 1632.9 |
| 2^24 | seq | scan100 | 1127.5 | 2258.4 | 839.0 | 670.7 | 1056.0 | 725.1 | 2022.7 | 2515.1 |
| 2^24 | seq | zipf mix | 815.6 | 1434.8 | 404.7 | 291.8 | 802.7 | 401.1 | 470.4 | 809.9 |
| 2^24 | uniform | load | 10.0 | 6.5 | 7.8 | 4.2 | 8.7 | 7.3 | 71.5 | 121.8 |
| 2^24 | uniform | get | 714.0 | 1329.0 | 309.0 | 233.0 | 707.0 | 310.6 | 424.6 | 658.9 |
| 2^24 | uniform | insert | 1055.3 | 1789.3 | 611.9 | 482.2 | 976.5 | 559.7 | 956.9 | 1681.9 |
| 2^24 | uniform | scan100 | 1127.4 | 2258.5 | 838.9 | 670.7 | 1055.4 | 725.4 | 2022.7 | 2512.4 |
| 2^24 | uniform | zipf mix | 815.3 | 1434.7 | 404.4 | 291.7 | 802.1 | 401.5 | 468.8 | 816.3 |

### L1d load misses per operation

| keys | dist | op | w-safe | w-fast | w-safe-native | w-fast-native | r-twin | r-twin-native | r-btreemap | r-bbtree |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | seq | load | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 1.5 | 0.8 |
| 2^20 | seq | get | 27.5 | 28.0 | 23.5 | 25.3 | 27.5 | 22.4 | 24.1 | 8.2 |
| 2^20 | seq | insert | 33.8 | 33.4 | 27.2 | 30.2 | 32.5 | 27.7 | 32.9 | 16.4 |
| 2^20 | seq | scan100 | 51.6 | 59.6 | 48.9 | 58.0 | 52.0 | 49.2 | 65.4 | 54.7 |
| 2^20 | seq | zipf mix | 27.3 | 27.5 | 22.4 | 24.8 | 27.1 | 23.0 | 22.3 | 10.4 |
| 2^20 | uniform | load | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 1.4 | 0.8 |
| 2^20 | uniform | get | 26.7 | 27.8 | 23.1 | 21.4 | 27.0 | 21.7 | 24.3 | 8.3 |
| 2^20 | uniform | insert | 34.1 | 34.0 | 33.2 | 31.2 | 34.2 | 30.7 | 31.7 | 16.6 |
| 2^20 | uniform | scan100 | 50.5 | 60.0 | 47.0 | 56.4 | 52.3 | 49.7 | 66.0 | 54.8 |
| 2^20 | uniform | zipf mix | 29.1 | 29.4 | 25.1 | 26.0 | 27.2 | 21.9 | 23.3 | 10.6 |
| 2^24 | seq | load | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 1.5 | 0.8 |
| 2^24 | seq | get | 34.3 | 35.0 | 29.6 | 29.2 | 32.8 | 28.5 | 33.4 | 12.7 |
| 2^24 | seq | insert | 52.3 | 48.4 | 51.3 | 45.2 | 51.2 | 50.0 | 59.7 | 39.8 |
| 2^24 | seq | scan100 | 59.7 | 66.9 | 58.4 | 64.8 | 59.7 | 57.9 | 72.9 | 59.2 |
| 2^24 | seq | zipf mix | 39.3 | 34.8 | 32.9 | 27.1 | 38.7 | 32.6 | 32.7 | 16.6 |
| 2^24 | uniform | load | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 1.4 | 0.8 |
| 2^24 | uniform | get | 32.7 | 33.9 | 28.4 | 26.7 | 32.1 | 25.9 | 31.4 | 12.2 |
| 2^24 | uniform | insert | 47.0 | 46.1 | 47.8 | 42.1 | 48.1 | 44.6 | 55.5 | 40.6 |
| 2^24 | uniform | scan100 | 56.4 | 65.6 | 50.7 | 61.5 | 57.0 | 52.4 | 72.3 | 58.8 |
| 2^24 | uniform | zipf mix | 35.5 | 35.1 | 33.5 | 26.6 | 36.2 | 34.6 | 33.5 | 16.8 |

### branch misses per operation

| keys | dist | op | w-safe | w-fast | w-safe-native | w-fast-native | r-twin | r-twin-native | r-btreemap | r-bbtree |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | seq | load | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| 2^20 | seq | get | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 6.7 | 0.3 |
| 2^20 | seq | insert | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 8.5 | 1.4 |
| 2^20 | seq | scan100 | 1.9 | 1.9 | 2.1 | 2.4 | 2.0 | 2.1 | 8.9 | 3.1 |
| 2^20 | seq | zipf mix | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 6.4 | 0.5 |
| 2^20 | uniform | load | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| 2^20 | uniform | get | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 6.7 | 0.5 |
| 2^20 | uniform | insert | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 8.5 | 1.9 |
| 2^20 | uniform | scan100 | 1.9 | 1.9 | 2.1 | 2.4 | 2.0 | 2.1 | 8.9 | 3.3 |
| 2^20 | uniform | zipf mix | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 6.4 | 0.9 |
| 2^24 | seq | load | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| 2^24 | seq | get | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 7.5 | 0.7 |
| 2^24 | seq | insert | 1.2 | 1.1 | 1.2 | 1.1 | 1.1 | 1.2 | 11.9 | 3.2 |
| 2^24 | seq | scan100 | 1.8 | 1.9 | 2.1 | 2.4 | 1.9 | 2.1 | 9.8 | 3.5 |
| 2^24 | seq | zipf mix | 0.2 | 0.1 | 0.2 | 0.1 | 0.2 | 0.2 | 7.7 | 0.9 |
| 2^24 | uniform | load | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| 2^24 | uniform | get | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 7.5 | 0.7 |
| 2^24 | uniform | insert | 1.2 | 1.1 | 1.2 | 1.1 | 1.1 | 1.2 | 11.9 | 3.7 |
| 2^24 | uniform | scan100 | 1.8 | 1.9 | 2.1 | 2.4 | 1.9 | 2.1 | 9.8 | 3.6 |
| 2^24 | uniform | zipf mix | 0.2 | 0.1 | 0.2 | 0.1 | 0.2 | 0.2 | 7.6 | 1.2 |

### cycles per operation (loaded host: not a measurement, rule 32)

| keys | dist | op | w-safe | w-fast | w-safe-native | w-fast-native | r-twin | r-twin-native | r-btreemap | r-bbtree |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | seq | load | 11.0 | 8.2 | 12.1 | 7.7 | 9.7 | 8.9 | 41.2 | 42.6 |
| 2^20 | seq | get | 1193.6 | 1481.5 | 841.6 | 826.3 | 1225.3 | 935.3 | 1368.9 | 1134.6 |
| 2^20 | seq | insert | 1620.8 | 1975.5 | 1624.8 | 1388.0 | 1693.7 | 1417.6 | 2240.5 | 1752.4 |
| 2^20 | seq | scan100 | 2060.6 | 2599.2 | 2215.0 | 1787.6 | 1701.7 | 1848.1 | 4116.8 | 3981.0 |
| 2^20 | seq | zipf mix | 1087.7 | 1406.0 | 887.5 | 863.8 | 1193.5 | 932.7 | 1255.1 | 1064.7 |
| 2^20 | uniform | load | 12.0 | 8.1 | 12.0 | 8.5 | 9.2 | 9.5 | 48.4 | 45.9 |
| 2^20 | uniform | get | 1287.2 | 1522.5 | 912.3 | 873.4 | 1245.3 | 905.7 | 1344.5 | 1146.2 |
| 2^20 | uniform | insert | 1678.0 | 1866.4 | 1457.7 | 1331.0 | 1512.1 | 1283.1 | 2460.8 | 2048.5 |
| 2^20 | uniform | scan100 | 2060.8 | 2554.6 | 2341.6 | 2142.0 | 1813.8 | 1847.2 | 3741.4 | 3696.0 |
| 2^20 | uniform | zipf mix | 977.7 | 1166.7 | 826.0 | 745.6 | 1005.8 | 794.8 | 1159.0 | 1002.6 |
| 2^24 | seq | load | 11.0 | 8.7 | 14.1 | 8.1 | 9.8 | 13.4 | 53.7 | 44.6 |
| 2^24 | seq | get | 2183.9 | 2752.3 | 1484.4 | 2111.7 | 2245.0 | 1371.4 | 2351.9 | 2368.6 |
| 2^24 | seq | insert | 2767.2 | 3025.5 | 2519.7 | 2622.2 | 2553.4 | 2279.0 | 4409.5 | 4800.4 |
| 2^24 | seq | scan100 | 2951.1 | 3578.8 | 2965.3 | 3471.2 | 2947.8 | 2989.9 | 5820.5 | 6239.4 |
| 2^24 | seq | zipf mix | 2104.0 | 2432.1 | 1920.1 | 2012.9 | 2092.0 | 1620.3 | 2537.0 | 2353.5 |
| 2^24 | uniform | load | 12.9 | 9.5 | 11.1 | 9.3 | 11.2 | 11.6 | 53.2 | 47.6 |
| 2^24 | uniform | get | 2489.2 | 3075.8 | 1826.8 | 2413.8 | 2530.5 | 2001.1 | 3573.1 | 3079.1 |
| 2^24 | uniform | insert | 3559.7 | 3711.9 | 2827.6 | 3437.8 | 3379.5 | 3202.4 | 6047.1 | 6026.1 |
| 2^24 | uniform | scan100 | 3832.3 | 4280.7 | 3896.5 | 4327.3 | 3781.2 | 4078.9 | 6468.4 | 6722.0 |
| 2^24 | uniform | zipf mix | 2226.6 | 2390.8 | 1760.2 | 1783.0 | 2167.6 | 1665.5 | 2320.0 | 2444.1 |

## Variants (the gap log's measured worth)

The same commit, `taskset -c 2,18 env OUT=$TMPDIR/var2 SIZES="20 24" spikes/r9200-treespike/variants.sh`: uniform keys, one run a cell (instruction counts repeat to the instruction; misses and cycles as above). `w-safe-simd`: Simd counts over the safe tree's inline arrays; `w-safe-copyout`: the safe tree splitting by copying a node out and back; `w-fast-scalar`: the fast tree with scalar counts; `r-twin-nohints`: the twin without `#[cold]`/`#[inline(never)]` on its split; `r-twin-prefetch`: the twin prefetching the next leaf in `scan`.

### instructions per operation

| keys | dist | op | w-safe | w-safe-simd | w-safe-copyout | w-fast | w-fast-scalar | w-safe-native | w-safe-simd-native | w-safe-copyout-native | w-fast-native | w-fast-scalar-native | r-twin-base | r-twin-nohints | r-twin-prefetch |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | uniform | load | 10.0 | 10.0 | 10.0 | 6.5 | 6.5 | 7.9 | 7.9 | 7.9 | 4.2 | 4.2 | 8.7 | 8.7 | 8.7 |
| 2^20 | uniform | get | 607.0 | 925.0 | 607.0 | 1105.0 | 574.0 | 262.0 | 258.0 | 262.0 | 199.0 | 203.0 | 602.0 | 602.0 | 602.0 |
| 2^20 | uniform | insert | 854.5 | 1240.4 | 859.6 | 1594.6 | 958.1 | 438.6 | 433.6 | 444.9 | 396.8 | 375.5 | 828.4 | 830.1 | 828.4 |
| 2^20 | uniform | scan100 | 1020.3 | 1344.3 | 1020.3 | 2034.3 | 1761.3 | 791.9 | 782.9 | 791.9 | 635.6 | 1215.5 | 951.9 | 951.9 | 1009.6 |
| 2^20 | uniform | zipf mix | 775.5 | 1157.6 | 778.8 | 1425.1 | 737.5 | 366.7 | 362.6 | 370.0 | 286.8 | 287.6 | 765.4 | 765.1 | 765.4 |
| 2^24 | uniform | load | 10.0 | 10.0 | 10.0 | 6.5 | 6.5 | 7.8 | 7.8 | 7.8 | 4.2 | 4.2 | 8.7 | 8.7 | 8.7 |
| 2^24 | uniform | get | 714.0 | 1095.0 | 714.0 | 1329.0 | 675.0 | 309.0 | 305.1 | 309.0 | 233.0 | 237.0 | 707.0 | 707.0 | 707.0 |
| 2^24 | uniform | insert | 1055.4 | 1441.3 | 1125.4 | 1789.3 | 1161.1 | 612.1 | 606.7 | 682.2 | 482.2 | 460.5 | 977.0 | 971.4 | 976.9 |
| 2^24 | uniform | scan100 | 1127.2 | 1514.4 | 1127.2 | 2258.5 | 1862.7 | 838.9 | 830.0 | 838.8 | 670.7 | 1250.8 | 1055.9 | 1055.8 | 1114.7 |
| 2^24 | uniform | zipf mix | 815.3 | 1197.5 | 822.0 | 1434.7 | 747.1 | 404.6 | 400.5 | 411.4 | 291.7 | 292.5 | 802.5 | 801.9 | 802.5 |

### L1d load misses per operation

| keys | dist | op | w-safe | w-safe-simd | w-safe-copyout | w-fast | w-fast-scalar | w-safe-native | w-safe-simd-native | w-safe-copyout-native | w-fast-native | w-fast-scalar-native | r-twin-base | r-twin-nohints | r-twin-prefetch |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | uniform | load | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 |
| 2^20 | uniform | get | 27.3 | 27.5 | 27.5 | 27.6 | 27.5 | 22.7 | 25.3 | 22.9 | 24.7 | 25.8 | 27.3 | 27.7 | 27.5 |
| 2^20 | uniform | insert | 34.8 | 33.2 | 34.8 | 33.3 | 34.9 | 31.6 | 33.0 | 33.7 | 31.0 | 31.3 | 33.2 | 33.9 | 34.6 |
| 2^20 | uniform | scan100 | 51.6 | 49.6 | 51.2 | 60.3 | 60.9 | 49.7 | 48.6 | 48.9 | 56.8 | 59.0 | 50.4 | 51.1 | 69.8 |
| 2^20 | uniform | zipf mix | 27.5 | 27.1 | 29.1 | 28.9 | 28.9 | 24.9 | 27.3 | 24.0 | 26.0 | 24.1 | 28.5 | 28.4 | 27.7 |
| 2^24 | uniform | load | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 | 0.4 |
| 2^24 | uniform | get | 32.6 | 31.1 | 33.8 | 33.7 | 34.2 | 28.0 | 26.5 | 28.7 | 27.7 | 29.0 | 33.7 | 33.3 | 32.6 |
| 2^24 | uniform | insert | 49.9 | 46.8 | 51.1 | 47.1 | 46.1 | 47.9 | 45.7 | 49.7 | 44.8 | 45.2 | 50.1 | 50.8 | 50.8 |
| 2^24 | uniform | scan100 | 57.9 | 57.1 | 57.3 | 66.6 | 67.2 | 56.5 | 56.1 | 53.3 | 63.8 | 65.5 | 58.6 | 59.4 | 76.1 |
| 2^24 | uniform | zipf mix | 40.4 | 37.6 | 42.0 | 36.6 | 36.4 | 36.2 | 36.6 | 35.2 | 30.8 | 32.7 | 41.8 | 39.2 | 39.5 |

### branch misses per operation

| keys | dist | op | w-safe | w-safe-simd | w-safe-copyout | w-fast | w-fast-scalar | w-safe-native | w-safe-simd-native | w-safe-copyout-native | w-fast-native | w-fast-scalar-native | r-twin-base | r-twin-nohints | r-twin-prefetch |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | uniform | load | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| 2^20 | uniform | get | -0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| 2^20 | uniform | insert | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 | 0.9 |
| 2^20 | uniform | scan100 | 1.9 | 1.9 | 1.9 | 1.9 | 1.8 | 2.1 | 2.1 | 2.1 | 2.4 | 2.3 | 2.0 | 1.9 | 1.9 |
| 2^20 | uniform | zipf mix | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.2 | 0.4 |
| 2^24 | uniform | load | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| 2^24 | uniform | get | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.1 | 0.1 |
| 2^24 | uniform | insert | 1.3 | 1.4 | 1.2 | 1.1 | 1.1 | 1.3 | 1.3 | 1.3 | 1.1 | 1.1 | 1.1 | 1.1 | 1.2 |
| 2^24 | uniform | scan100 | 1.9 | 1.9 | 1.9 | 1.9 | 1.8 | 2.1 | 2.1 | 2.1 | 2.4 | 2.3 | 1.9 | 1.9 | 1.9 |
| 2^24 | uniform | zipf mix | 0.2 | 0.2 | 0.3 | 0.1 | 0.1 | 0.2 | 0.2 | 0.2 | 0.1 | 0.1 | 0.2 | 0.2 | 0.2 |

### cycles per operation (loaded host: not a measurement, rule 32)

| keys | dist | op | w-safe | w-safe-simd | w-safe-copyout | w-fast | w-fast-scalar | w-safe-native | w-safe-simd-native | w-safe-copyout-native | w-fast-native | w-fast-scalar-native | r-twin-base | r-twin-nohints | r-twin-prefetch |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | uniform | load | 12.7 | 16.2 | 11.8 | 10.6 | 9.5 | 12.6 | 14.2 | 17.4 | 10.2 | 8.3 | 12.7 | 14.5 | 13.8 |
| 2^20 | uniform | get | 1357.1 | 1509.8 | 1312.7 | 1670.5 | 1450.7 | 988.1 | 892.3 | 979.2 | 956.4 | 919.9 | 1346.8 | 1343.5 | 1351.6 |
| 2^20 | uniform | insert | 1692.2 | 1972.2 | 1658.2 | 2128.3 | 1694.7 | 1573.6 | 1438.9 | 1410.8 | 1314.6 | 1474.2 | 1708.4 | 1769.2 | 1756.6 |
| 2^20 | uniform | scan100 | 2189.8 | 2966.4 | 2336.3 | 2561.2 | 2359.7 | 2247.5 | 2366.1 | 2314.6 | 2218.0 | 2674.8 | 2385.8 | 2467.4 | 2221.7 |
| 2^20 | uniform | zipf mix | 1229.1 | 1343.6 | 1103.2 | 1345.7 | 1097.6 | 874.0 | 805.9 | 970.5 | 818.1 | 906.9 | 1255.3 | 1189.7 | 1225.1 |
| 2^24 | uniform | load | 13.9 | 13.4 | 13.5 | 10.5 | 11.7 | 15.5 | 16.7 | 12.2 | 9.2 | 8.6 | 12.1 | 14.1 | 11.2 |
| 2^24 | uniform | get | 2576.3 | 2821.2 | 2328.5 | 3206.7 | 2837.3 | 1829.3 | 1795.6 | 1783.0 | 2456.0 | 2358.5 | 2398.0 | 2405.6 | 2447.4 |
| 2^24 | uniform | insert | 3376.0 | 4060.8 | 3297.9 | 3679.4 | 3559.2 | 3286.0 | 3394.0 | 3132.6 | 3083.2 | 3187.0 | 3003.1 | 2995.8 | 3135.9 |
| 2^24 | uniform | scan100 | 3632.2 | 3702.9 | 3711.6 | 4051.1 | 4094.0 | 3504.5 | 3416.3 | 3908.9 | 3958.1 | 4166.2 | 3302.0 | 3358.3 | 3871.1 |
| 2^24 | uniform | zipf mix | 1976.8 | 2503.3 | 1911.0 | 2347.3 | 2126.8 | 1643.9 | 1690.5 | 1885.7 | 1989.3 | 1795.9 | 1905.8 | 2032.2 | 2007.0 |

## 2026-11-21, round r9200 stream TreePrims: the primitives used (loaded host)

Branch r9200-treeprims at af750e47b, `taskset -c 18 env BASE_WEIR=<r9200-treespike's weir> BASE_T=<its bench/tree> OUT=$TMPDIR/meas CPU=18 RUNS=1 spikes/r9200-treeprims/measure.sh`: 2^20 and 2^24 keys, 1 000 000 operations a class, one run a cell, pinned to CPU 18 while this stream's test suites ran on CPUs 2 and 18 (load 45–50): instructions and branch misses are a measurement, L1d misses repeat to about ±10%, cycles are none (rule 32). `-before` is the base's program built by the base's `weir`; `w-safe` now copies a split leaf's upper half by `r.keys[..LCAP - HALF].copy_from_slice(&l.keys[HALF..])` (one `memcpy` a column, decision 9420) and both trees write `1usize << lg` with `lg: u64` (decision 9422; in `main` only); `-prefetch` (spikes/r9200-treeprims/) prefetches the next leaf's eight value lines in `scan` (decision 9423), as the twin's `--cfg prefetch`. Every binary printed the same checksum in every cell; the randomized test passed on all twelve.

Instructions per operation, uniform keys (sequential keys within 0.1 of these):

| keys | op | w-safe-before | w-safe | w-safe-prefetch | w-safe-before-native | w-safe-native | w-safe-prefetch-native | w-fast-before | w-fast | w-fast-prefetch | w-fast-before-native | w-fast-native | w-fast-prefetch-native |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^20 | get | 607.0 | 607.0 | 607.0 | 262.0 | 262.0 | 262.0 | 1105.0 | 1105.0 | 1105.0 | 199.0 | 199.0 | 195.0 |
| 2^20 | insert | 854.5 | 854.4 | 854.4 | 438.6 | 438.3 | 438.4 | 1594.6 | 1594.6 | 1593.6 | 396.8 | 396.8 | 394.8 |
| 2^20 | scan100 | 1020.3 | 1020.3 | 1059.0 | 791.9 | 791.9 | 836.5 | 2034.3 | 2034.3 | 2069.7 | 635.6 | 635.6 | 695.3 |
| 2^20 | zipf mix | 775.5 | 774.8 | 774.8 | 366.7 | 366.5 | 366.5 | 1425.1 | 1425.1 | 1425.1 | 286.8 | 286.8 | 285.7 |
| 2^24 | get | 714.0 | 713.9 | 713.9 | 309.0 | 308.9 | 309.0 | 1329.0 | 1329.0 | 1329.0 | 233.0 | 233.0 | 229.0 |
| 2^24 | insert | 1055.1 | 1043.7 | 1043.7 | 612.3 | 607.8 | 607.8 | 1789.3 | 1789.3 | 1788.3 | 482.2 | 482.2 | 480.2 |
| 2^24 | scan100 | 1127.2 | 1127.2 | 1166.1 | 839.0 | 838.9 | 883.4 | 2258.5 | 2258.5 | 2294.0 | 670.7 | 670.7 | 729.4 |
| 2^24 | zipf mix | 815.2 | 813.7 | 813.9 | 404.7 | 404.2 | 404.2 | 1434.7 | 1434.7 | 1434.6 | 291.7 | 291.7 | 290.6 |

L1d load misses per operation, uniform keys: get 24.6 / 25.2 / 26.4 (safe before / after / prefetch) at 2^20, 35.5 / 34.7 / 35.8 at 2^24; insert 31.5 / 31.0 / 30.9 and 57.1 / 56.1 / 53.5; scan100 49.9 / 51.3 / 65.4 and 61.7 / 59.8 / 74.4 (the counter counts the eight prefetches a leaf as misses, as on the twin); the fast tree's within ±1.5 of before but scan100 with prefetch, 62.2 → 72.9 and 69.6 → 80.4. Branch misses unchanged (0.0–0.1 a get, 0.9–1.6 an insert, 2.1–3.8 a scan). No row got worse in instructions: the safe tree's insert is −1.1% at 2^24 (−0.7% natively), the rest equal within 0.2; the prefetch variants cost 35–60 instructions a scan and stay out of the measured programs.

## In-place split (round r9200, stream DisjointIndex)

`tree_safe.weir`'s `split` and `grow` now borrow the split node and the new node of the same pool at once (`if x == right { return }` states that a new id differs from every old one; core.md R-Disjoint clause 3, decision 9490), move the upper half by one loop per column, and no longer build the new node in a local and push it; `insert`, `inner_put` and `remove` call `copy_within` through the one node borrow (decision 9491). `before` is the file at 52d91f75b, `after` the file at the commit that adds this section, both built by `weir` from branch r9200-disjointindex at 4aefaf363 (its `src/` change is the checker's alone). `taskset -c 15,31 python3 bench/tree/measure.py OUT 15 "20 24" 1000000 3 "0 1" w-safe-before w-safe-after w-safe-native-before w-safe-native-after`, pinned to CPU 15 of the same host, one-minute load 30–38. Only insert's rows changed: every other class ran the same instructions within 0.1 per operation (the last digit of 2^20 uniform bulk load native, 7.8 against 7.9, and of 2^24 seq scan100, 1127.4 against 1127.5, are the counter's noise; their code did not change). The native and interpreted randomized tests print the outcomes they printed before (`14 1 6 300000`: 12354525384; `weir run … -- 11 0 6 1500`: 35138419). A first in-place version that moved keys, values and the left half's `NONE` fill in one loop ran *more* instructions at 2^20 (855.7 against 854.5): LLVM turns each one-column loop into a `memcpy`/`memset` but not the interleaved one.

### instructions per insert

| keys | dist | op | w-safe-before | w-safe-after | w-safe-native-before | w-safe-native-after |
|---|---|---|---:|---:|---:|---:|
| 2^20 | seq | insert | 854.6 | 851.0 | 438.7 | 438.1 |
| 2^20 | uniform | insert | 854.5 | 850.9 | 438.6 | 438.0 |
| 2^24 | seq | insert | 1055.1 | 1012.5 | 612.2 | 571.8 |
| 2^24 | uniform | insert | 1055.3 | 1012.5 | 612.3 | 571.7 |

### L1d load misses per insert

| keys | dist | op | w-safe-before | w-safe-after | w-safe-native-before | w-safe-native-after |
|---|---|---|---:|---:|---:|---:|
| 2^20 | seq | insert | 34.6 | 31.8 | 32.8 | 32.7 |
| 2^20 | uniform | insert | 30.9 | 26.4 | 25.3 | 27.0 |
| 2^24 | seq | insert | 43.6 | 44.0 | 41.4 | 43.7 |
| 2^24 | uniform | insert | 46.4 | 47.3 | 47.2 | 44.9 |

### branch misses per insert

| keys | dist | op | w-safe-before | w-safe-after | w-safe-native-before | w-safe-native-after |
|---|---|---|---:|---:|---:|---:|
| 2^20 | seq | insert | 0.9 | 0.9 | 0.9 | 0.9 |
| 2^20 | uniform | insert | 0.9 | 0.9 | 0.9 | 0.9 |
| 2^24 | seq | insert | 1.2 | 1.2 | 1.2 | 1.2 |
| 2^24 | uniform | insert | 1.2 | 1.2 | 1.2 | 1.2 |

### cycles per insert (loaded host: not a measurement, rule 32)

| keys | dist | op | w-safe-before | w-safe-after | w-safe-native-before | w-safe-native-after |
|---|---|---|---:|---:|---:|---:|
| 2^20 | seq | insert | 1850.3 | 1898.0 | 1544.8 | 1468.7 |
| 2^20 | uniform | insert | 2054.9 | 2334.9 | 1899.2 | 1780.2 |
| 2^24 | seq | insert | 3934.7 | 4018.4 | 3597.7 | 3470.8 |
| 2^24 | uniform | insert | 3440.1 | 3386.2 | 3107.6 | 3320.2 |

## CPU features as capabilities: the default build dispatches (round r9200, decisions 9470–9474)

Both trees dispatch their in-node counts once per run (`if Cpu.avx2() { with HasAvx2 { with Wide { run(…) } } } else { with Narrow { run(…) } }`, README.md "The dispatch"), and native lowering compiles every instance holding the token with AVX2 (systems.md §18.4, decisions 9463–9466). Before: deeb5cb8d (spikes/r9200-cpufeatures/before.txt); after: 3052f86dc (spikes/r9200-cpufeatures/after.txt); both `CPU=13 BBTREE=0 RUNS=3 bench/tree/run.sh`, compared by `spikes/r9200-cpufeatures/after.sh`; host load 32–49, so cycles are not a measurement (rule 32). Instructions per operation, default build before → after, against today's `--target-cpu native` row:

| keys | op | w-safe | w-safe-native | w-fast | w-fast-native |
|---|---|---|---|---|---|
| 2^20 | get | 607.0 → 262.0 | 262.0 | 1105.0 → 199.0 | 199.0 |
| 2^20 | insert | 854.5 → 439.0 | 438.7 | 1594.6 → 398.9 | 396.9 |
| 2^24 | get | 714.0 → 309.1 | 309.0 | 1329.0 → 233.0 | 233.0 |
| 2^24 | insert | 1055.3 → 648.4 | 612.1 | 1789.3 → 501.4 | 482.1 |
| 2^20 | scan100 | 1020.4 → 791.9 | 791.9 | 2034.6 → 640.9 | 635.7 |

The target (default build within 5% of the native row) holds for every get and insert but the safe tree's insert at 2^24, +5.9% (648.4 against 612.1), whose cause is not isolated [INFERENCE: decision 9465's vectors in memory across non-inlined calls, which a native build does not pay]. Rows that moved the wrong way: the default builds' scan branch misses rose from 1.9–2.0 to 2.1–2.4 per scan, the native rows' own figures (the default build now runs the native build's code); `w-fast-native`'s load rose from 4.2 to 4.3 instructions per key; `r-twin-native`'s insert L1d misses at 2^24 (a Rust binary this change does not build) from 45.1 to 48.9, noise of a loaded host.
