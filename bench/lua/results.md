# bench/lua: a run

2026-12-31, Ryzen 9 5950X, clang 23.1, `weir build -O`, `lua5.4` 5.4.9 as the distribution builds it, `REPEAT=3 bench/lua/run.sh` on one cpu of a loaded host: instructions are steady, cycles move by about 10% from run to run.

| script | cycles (M) | lua5.4 | ratio | instructions (M) | lua5.4 | ratio |
|---|---|---|---|---|---|---|
| bitops | 794 | 338 | 2.35 | 1845 | 832 | 2.22 |
| bytes | 423 | 225 | 1.88 | 955 | 477 | 2.00 |
| concatbig | 218 | 386 | 0.56 | 260 | 327 | 0.80 |
| dynkeys | 175 | 213 | 0.82 | 325 | 381 | 0.85 |
| fib | 1058 | 746 | 1.42 | 2270 | 1700 | 1.34 |
| fields | 1170 | 932 | 1.26 | 2516 | 1790 | 1.41 |
| floats | 388 | 308 | 1.26 | 885 | 595 | 1.49 |
| fmt | 1078 | 1032 | 1.04 | 1613 | 1558 | 1.04 |
| gcstr | 2196 | 6509 | 0.34 | 1479 | 2870 | 0.52 |
| gsubcb | 34 | 25 | 1.36 | 77 | 45 | 1.71 |
| insrem | 1367 | 1430 | 0.96 | 2987 | 2437 | 1.23 |
| ipairs | 145 | 232 | 0.62 | 398 | 553 | 0.72 |
| matchf | 193 | 98 | 1.97 | 405 | 214 | 1.89 |
| meta | 1343 | 984 | 1.36 | 2752 | 1944 | 1.42 |
| objects | 550 | 399 | 1.38 | 828 | 628 | 1.32 |
| pairs | 390 | 394 | 0.99 | 778 | 751 | 1.04 |
| pcall | 419 | 440 | 0.95 | 944 | 936 | 1.01 |
| queens | 24 | 18 | 1.33 | 50 | 33 | 1.52 |
| sieve | 809 | 486 | 1.66 | 1662 | 842 | 1.97 |
| sort | 2311 | 1606 | 1.44 | 4843 | 3197 | 1.51 |
| sortdef | 213 | 264 | 0.81 | 409 | 536 | 0.76 |
| strings | 1214 | 1820 | 0.67 | 1716 | 1487 | 1.15 |
| subs | 589 | 303 | 1.94 | 1249 | 621 | 2.01 |
| tostr | 1053 | 1378 | 0.76 | 1695 | 2270 | 0.75 |
| trees | 509 | 588 | 0.87 | 606 | 768 | 0.79 |
| unmcmp | 1124 | 715 | 1.57 | 2400 | 1527 | 1.57 |
| upval | 960 | 583 | 1.65 | 2310 | 1422 | 1.62 |
| vararg | 1080 | 696 | 1.55 | 2414 | 1588 | 1.52 |

- Where the program's own work is the loop over instructions (`fib`, `floats`, `queens`, `sort`), it takes 1.3 to 1.5 times the instructions. Lua's loop jumps from each instruction to the next through a table of labels; this one is a `match` in a `loop`, one jump for all.
- Where the work is memory (`gcstr`, `trees`, `concatbig`, `dynkeys`), it takes less: an object is dropped by its owner, and a collection is a walk over rows.
- `bitops`, `bytes`, `matchf` and `subs` are the worst, near 2. A call of the library goes through its arguments' checks and three functions, and a value written as a tag and a payload is read back as 16 bytes at once, which no processor forwards. The second is the compiler's (`xs[to] = xs[from]` of an enum).
