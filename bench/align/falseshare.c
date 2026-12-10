// falseshare: the hardware's own false-sharing cost, for scale beside lockfree.weir. THREADS
// threads, thread i pinned to the i-th CPU of a list, each adding 1 to its own 8-byte counter ITERS
// times; the counters sit in one array of `struct c8` (8 bytes apart: eight to a 64-byte line),
// `struct c64` (`alignas(64)`: one to a line) or `struct c128` (`alignas(128)`: one to a pair of
// lines, as crossbeam's `CachePadded` pads on x86_64). `atomic` increments with a relaxed
// `atomic_fetch_add` (`lock xadd`), `store` with a relaxed load and store (a plain `add` to
// memory's traffic without the lock). Prints the median thread's nanoseconds per increment.
//   falseshare <atomic|store> <8|64|128> <cpu,cpu,...> <iters>
// `spread` asks the same of lines that miss: each thread owns 2 MiB of 64-byte lines (four times
// its L2) and adds 1 to the first word of one of them, chosen at random, per iteration (a plain
// load and store). The threads' lines interleave in aligned granules: with 64 a line's neighbours
// are other threads' (what the L2 Up/Down prefetcher, AMD 56665 §2.12.1, may fetch); with 128 a
// line's pair-mate is its owner's; 256 and 4096 widen the run; 0 gives each thread one contiguous
// block.
//   falseshare spread <64|128|256|4096|0> <cpu,cpu,...> <iters>
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdalign.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

struct c8 { _Atomic uint64_t v; };
struct c64 { alignas(64) _Atomic uint64_t v; };
struct c128 { alignas(128) _Atomic uint64_t v; };

#define MAXT 32
static alignas(128) struct c8 a8[MAXT];
static alignas(128) struct c64 a64[MAXT];
static alignas(128) struct c128 a128[MAXT];

static int nthreads, use_atomic, stride, spread;
enum { SPREAD_BYTES = 2 << 20, SPREAD_LINES = SPREAD_BYTES / 64 };
static unsigned char *spread_buf;
static long iters;
static int cpus[MAXT];
static _Atomic int ready, go;
static double ns[MAXT];

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e9 + t.tv_nsec;
}

// Thread i's line k of the spread buffer: its lines come in runs of 2^shift (a granule of
// 64 << shift bytes, aligned), the threads' runs interleaved; shift 15 is one run per thread. One
// formula for every granule, so the index costs the same.
static int shift;
static size_t spread_line(int i, size_t k) {
    return ((k >> shift) * nthreads + i) << shift | (k & ((1u << shift) - 1));
}

static void spread_run(int i) {
    uint64_t x = 0x9E3779B97F4A7C15ull * (i + 1);
    for (size_t k = 0; k < SPREAD_LINES; k++) spread_buf[spread_line(i, k) * 64] = 0;
    atomic_fetch_add(&ready, 1);
    while (!atomic_load(&go)) {}
    double t0 = now();
    for (long n = 0; n < iters; n++) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        volatile uint64_t *p = (volatile uint64_t *)(spread_buf + spread_line(i, x & (SPREAD_LINES - 1)) * 64);
        *p = *p + 1;
    }
    ns[i] = (now() - t0) / iters;
}

static void *worker(void *arg) {
    int i = (int)(intptr_t)arg;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpus[i], &set);
    pthread_setaffinity_np(pthread_self(), sizeof set, &set);
    if (spread) {
        spread_run(i);
        return NULL;
    }
    _Atomic uint64_t *c = stride == 8 ? &a8[i].v : stride == 64 ? &a64[i].v : &a128[i].v;
    atomic_fetch_add(&ready, 1);
    while (!atomic_load(&go)) {}
    double t0 = now();
    if (use_atomic) {
        for (long k = 0; k < iters; k++) atomic_fetch_add_explicit(c, 1, memory_order_relaxed);
    } else {
        for (long k = 0; k < iters; k++) {
            uint64_t v = atomic_load_explicit(c, memory_order_relaxed);
            atomic_store_explicit(c, v + 1, memory_order_relaxed);
        }
    }
    ns[i] = (now() - t0) / iters;
    return NULL;
}

static int cmp(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: falseshare <atomic|store|spread> <8|64|128|0> <cpus> <iters>\n");
        return 2;
    }
    use_atomic = strcmp(argv[1], "atomic") == 0;
    spread = strcmp(argv[1], "spread") == 0;
    if (spread) {
        int g = atoi(argv[2]);
        shift = g == 0 ? 15 : __builtin_ctz((unsigned)g / 64);
    }
    stride = atoi(argv[2]);
    iters = atol(argv[4]);
    for (char *s = strtok(argv[3], ","); s && nthreads < MAXT; s = strtok(NULL, ",")) {
        cpus[nthreads++] = atoi(s);
    }
    if (spread) {
        spread_buf = aligned_alloc(4096, (size_t)nthreads * SPREAD_BYTES);
        madvise(spread_buf, (size_t)nthreads * SPREAD_BYTES, MADV_HUGEPAGE);
    }
    pthread_t t[MAXT];
    for (int i = 0; i < nthreads; i++) pthread_create(&t[i], NULL, worker, (void *)(intptr_t)i);
    while (atomic_load(&ready) < nthreads) {}
    atomic_store(&go, 1);
    for (int i = 0; i < nthreads; i++) pthread_join(t[i], NULL);
    uint64_t sum = 0;
    if (spread) {
        for (size_t l = 0; l < (size_t)nthreads * SPREAD_LINES; l++) sum += *(uint64_t *)(spread_buf + l * 64);
        if (sum != (uint64_t)nthreads * (uint64_t)iters) {
            fprintf(stderr, "lost increments: %llu\n", (unsigned long long)sum);
            return 1;
        }
        sum = 0;
        qsort(ns, nthreads, sizeof ns[0], cmp);
        printf("%.3f\n", ns[nthreads / 2]);
        return 0;
    }
    for (int i = 0; i < nthreads; i++) {
        sum += stride == 8 ? a8[i].v : stride == 64 ? a64[i].v : a128[i].v;
    }
    if (sum != (uint64_t)nthreads * (uint64_t)iters) {
        fprintf(stderr, "lost increments: %llu\n", (unsigned long long)sum);
        return 1;
    }
    qsort(ns, nthreads, sizeof ns[0], cmp);
    printf("%.3f\n", ns[nthreads / 2]);
    return 0;
}
