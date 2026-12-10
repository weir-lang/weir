# Ray tracer against C++

`raytrace.weir` is smallpt, Kevin Beason's 99-line path tracer (MIT, `LICENSE-smallpt.txt`), as ported to Weir by github.com/antoyo (gist d43ac3c0aae271ea1140d8a8da46084d), and `smallpt.cpp` its C++ twin, the same smallpt parallelized with `std::thread` (gist b2ec4e2fc9e43f7bb30247658cc9389c). Both render the same 1024×768 Cornell box, 2×2 subpixels, the sample count per pixel given as the first argument, a thread per CPU taking rows from an atomic counter, each row's random numbers seeded from the row alone, and write it as a text PPM, `image.ppm`.

The two sides run the same algorithm on the same numbers: the same 48-bit LCG as `erand48`, the same libm calls, the same evaluation order, so the Weir image is g++'s byte for byte (clang++ evaluates the two radiance calls of a refraction in the other order, which the C++ leaves unspecified, so its image differs). Each side has the changes that make it fast without changing what it computes:

- Weir: each thread accumulates its row on the stack and takes the image's lock once a row (the port took it once a subpixel, 3.1 M acquisitions); `sin` and `cos` of one angle are one call to libm's `sincos`, which g++ fuses on the C++ side; the PPM is formatted straight into a `std::fs::BufferedWriter`, `write_fmt(&f"{r} {g} {b} ")`, no `String` a pixel and a write a buffer (decisions 10448, 10449).
- C++: `erand48` is the same LCG inlined (glibc's is three calls deep, 10% of the run), which the Weir program writes too.

Build and run (perf and bc on `PATH`):

    cargo build --release
    bench/raytrace/run.sh             # 4 40 200 spp; REPEAT=…, CPU=native, WEIR=…, OUT=…

`run.sh` builds Weir with `weir build -O` (clang `-O2`), the twin with g++ `-O3` and clang++ `-O2 -fno-math-errno` (without it clang keeps a libm call beside each `sqrt` for `errno`; g++ needs none), all for baseline x86-64 (`CPU=native` builds both for the host, the twin with `-ffp-contract=off` so neither side fuses multiplies into FMAs and the images stay comparable), checks Weir's image against g++'s, and prints wall time, task clock, cycles and instructions. `results.md` holds the last run.
