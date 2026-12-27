# Results

## 2026-12-26, at c76c1b424e with the program rewritten

Host AMD Ryzen 9 5950X (16 cores, 32 threads), Linux 7.3, g++ 16.2.1, clang 23.1.7. The host was busy (load 45 to 60), so read the cycles and instructions, not the wall times: `perf stat -r 5` at 4 and 40 samples per pixel, `-r 2` at 200, summed over all threads; wall time is of one run, the previous program's the mean of five. "Previous" is the Weir program of the section below, built by this tree. Every Weir image is g++'s at the same sample count, byte for byte.

| build | spp | wall s | cycles (G) | instructions (G) |
|---|---|---|---|---|
| **Weir -O** | 4 | 0.223 | **12.9** | 13.4 |
| Weir -O, previous | 4 | 0.348 | 15.9 | 23.1 |
| g++ -O3 | 4 | 0.304 | 16.5 | 22.9 |
| clang++ -O2 -fno-math-errno | 4 | 0.343 | 19.3 | 24.3 |
| Weir -O --target-cpu native | 4 | 0.235 | 12.5 | 13.3 |
| g++ -O3 -march=native -ffp-contract=off | 4 | 0.331 | 15.7 | 20.1 |
| **Weir -O** | 40 | 1.869 | **125.6** | 128.9 |
| Weir -O, `WEIR_CPU=none` | 40 | | 148.8 | 218.1 |
| Weir -O, previous | 40 | 2.519 | 156.1 | 225.6 |
| g++ -O3 | 40 | 2.261 | 158.5 | 215.8 |
| clang++ -O2 -fno-math-errno | 40 | 2.498 | 187.0 | 230.9 |
| Weir -O --target-cpu native | 40 | 1.982 | 121.7 | 128.8 |
| g++ -O3 -march=native -ffp-contract=off | 40 | 2.571 | 152.2 | 188.4 |
| **Weir -O** | 200 | 9.282 | **616.1** | 640.7 |
| g++ -O3 | 200 | 11.291 | 787.0 | 1072.8 |
| clang++ -O2 -fno-math-errno | 200 | 12.888 | 936.3 | 1148.4 |

**Where the 20% came from.** The nine spheres are met as three vectors of four with no branch, where the twin and the previous program test one at a time, each with a branch on the discriminant: 43% fewer instructions at 40 spp. With AVX2 masked (`WEIR_CPU=none`), two lanes an instruction, it still runs 5% fewer cycles than the previous program. g++ given AVX2 (`-march=native`) saves 4%, its loop still one sphere at a time.

**What was left out.** `std::math`'s `sin_cos` in place of the C library's `sincos` ran 7% fewer cycles still at 40 spp, but differs from it in a last bit now and then, which sent paths elsewhere in 15 of the 786,432 pixels at 40 spp and one at 200.

## 2026-11-26, at bdb014c29, the previous program

Host AMD Ryzen 9 5950X (16 cores, 32 threads), Linux 7.3, g++ 16.2.1, clang 23.1.5. `perf stat -r 5` at 4 and 40 samples per pixel, `-r 2` at 200; wall time is the mean, cycles and instructions are summed over all threads. "Original" is each gist as written (g++ `-O3`; the Weir port with this tree's std), "optimized" the twin here and the Weir program before its rewrite. Every Weir and g++ image at one sample count is the same file (md5); clang++'s differs by its evaluation order (README.md).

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
