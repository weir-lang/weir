# Ray tracer against C++

`raytrace.weir` is smallpt, Kevin Beason's 99-line path tracer (MIT, `LICENSE-smallpt.txt`), written in Weir (after a first port by github.com/antoyo, gist d43ac3c0aae271ea1140d8a8da46084d), and `smallpt.cpp` its C++ twin, the same smallpt parallelized with `std::thread` (gist b2ec4e2fc9e43f7bb30247658cc9389c). Both render the same 1024×768 Cornell box, 2×2 subpixels, the sample count per pixel given as the first argument, a thread per CPU taking rows as each is free, each row's random numbers seeded from the row alone, and write it as a text PPM, `image.ppm`.

The two sides run the same algorithm on the same numbers: the same 48-bit LCG as `erand48`, the same `sincos` of the C library, the same evaluation order, so the Weir image is g++'s byte for byte (clang++ evaluates the two radiance calls of a refraction in the other order, which the C++ leaves unspecified, so its image differs). Each side has the changes that make it fast without changing what it computes:

- Weir: a ray meets the spheres four at a time, their centers and radii in columns read as `Simd<f64, 4>`, under `with Widest`, which picks the widest instructions the CPU has while the build stays baseline x86-64; the twin tests one sphere at a time, as smallpt does, so this is a difference of layout and not of compilers. A row is an item of a `std::parallel` loop that computes and formats its text, so `pow` and the formatting run on every thread, and the program writes the rows in order through a `BufferedWriter`; the twin formats the whole image on one thread.
- C++: `erand48` is the same LCG inlined (glibc's is three calls deep, 10% of the run), which the Weir program writes too, as a handler.

Build and run (perf and bc on `PATH`):

    cargo build --release
    bench/raytrace/run.sh             # 4 40 200 spp; REPEAT=…, CPU=native, WEIR=…, OUT=…

`run.sh` builds Weir with `weir build -O` (clang `-O2`), the twin with g++ `-O3` and clang++ `-O2 -fno-math-errno` (without it clang keeps a libm call beside each `sqrt` for `errno`; g++ needs none), all for baseline x86-64 (`CPU=native` builds both for the host, the twin with `-ffp-contract=off` so neither side fuses multiplies into FMAs and the images stay comparable), checks Weir's image against g++'s, and prints wall time, task clock, cycles and instructions. `results.md` holds the runs. `WEIR_CPU=none` in the environment of the Weir binary keeps `Widest` to baseline instructions.
