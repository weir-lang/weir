# Results

## 2026-11-26, at bdb014c29

Host AMD Ryzen 9 5950X (16 cores, 32 threads), Linux 7.3, g++ 16.2.1, clang 23.1.5. `perf stat -r 5` at 4 and 40 samples per pixel, `-r 2` at 200; wall time is the mean, cycles and instructions are summed over all threads. "Original" is each gist as written (g++ `-O3`; the Weir port with this tree's std), "optimized" the programs here. Every Weir and g++ image at one sample count is the same file (md5); clang++'s differs by its evaluation order (README.md).

| build | spp | wall s | cycles (G) | instructions (G) |
|---|---|---|---|---|
| g++ -O3, original | 4 | 0.223 | 18.6 | 27.3 |
| Weir -O, original | 4 | 1.140 | 33.2 | 32.4 |
| g++ -O3, optimized | 4 | 0.198 | 16.6 | 22.9 |
| clang++ -O2 -fno-math-errno, optimized | 4 | 0.219 | 19.6 | 24.2 |
| **Weir -O, optimized** | 4 | **0.183** | 16.2 | 23.1 |
| g++ -O3 -march=native -ffp-contract=off | 4 | 0.203 | 16.4 | 20.1 |
| Weir -O --target-cpu native | 4 | 0.176 | 15.7 | 19.5 |
| g++ -O3, original | 40 | 1.606 | 182.4 | 261.4 |
| Weir -O, original | 40 | 1.972 | 173.4 | 243.4 |
| g++ -O3, optimized | 40 | 1.387 | 161.0 | 215.7 |
| clang++ -O2 -fno-math-errno, optimized | 40 | 1.600 | 191.2 | 230.7 |
| **Weir -O, optimized** | 40 | **1.364** | 159.1 | 225.8 |
| g++ -O3 -march=native -ffp-contract=off | 40 | 1.387 | 159.8 | 188.3 |
| Weir -O --target-cpu native | 40 | 1.330 | 154.2 | 189.9 |
| g++ -O3, optimized | 200 | 6.655 | 804.2 | |
| **Weir -O, optimized** | 200 | **6.613** | 793.8 | |
| g++ -O3 -march=native -ffp-contract=off | 200 | 6.607 | 798.8 | |
| Weir -O --target-cpu native | 200 | 6.469 | 768.2 | |

**What the originals differed by.** At 4 spp the original Weir took 1.14 s against g++'s 0.22: a lock per subpixel (8.9 M `futex` calls) and a `pwrite` per pixel (786,433), both fixed in the program, the second through std's new `BufferedWriter`. Its path tracing was already 5% fewer cycles than g++'s at 40 spp, mostly from its `erand48` being inlined where glibc's is a call chain.

**Optimized, the same algorithm on both sides.** Weir runs 1–3% fewer cycles than g++ `-O3` and 17% fewer than clang++ on the same LLVM, and is ahead in wall time at every sample count: 8% at 4 spp, where writing the 5.8 MB PPM is a larger part of the run (Weir formats each pixel into its file buffer, the C++ through stdio's `fprintf`; the two phases were not timed apart), 2% at 40 and 1% at 200. g++ executes 4% fewer instructions at 40 spp; Weir's run at a higher IPC. Built for the host with no FMA contraction on either side, Weir runs 3–4% fewer cycles and is 2–13% ahead in wall time. g++ with FMA contraction, its default under `-march=native`, ran about as fast as Weir's host build in an earlier run (1.328 s at 40 spp) and computes a different image, so it is not a row here.
