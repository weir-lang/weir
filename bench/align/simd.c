// simd.c: simd.weir's kernels in C intrinsics, for the hardware's own split-load cost. Four
// WIDTH-byte unaligned loads (`_mm_loadu_si128` / `_mm256_loadu_si256`) an iteration, into four
// `paddb` accumulators (kernel 0) or `pcmpeqb` + `pmovmskb` ORed together (kernel 1), over SIZE
// bytes starting OFF bytes past a 64-aligned address of a `malloc`ed buffer filled by the same
// LCG. Build with -DWIDTH=16 (SSE2) or -DWIDTH=32 -mavx2. Prints the checksum, then the
// nanoseconds REPS passes took.
//   simd <size> <off> <reps> <kernel>
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifndef WIDTH
#define WIDTH 16
#endif

#if WIDTH == 16
typedef __m128i V;
#define LOAD(p) _mm_loadu_si128((const __m128i *)(p))
#define ADD _mm_add_epi8
#define EQ _mm_cmpeq_epi8
#define MASK(v) ((uint64_t)(uint32_t)_mm_movemask_epi8(v))
#define SPLAT _mm_set1_epi8
#define ZERO _mm_setzero_si128
#else
typedef __m256i V;
#define LOAD(p) _mm256_loadu_si256((const __m256i *)(p))
#define ADD _mm256_add_epi8
#define EQ _mm256_cmpeq_epi8
#define MASK(v) ((uint64_t)(uint32_t)_mm256_movemask_epi8(v))
#define SPLAT _mm256_set1_epi8
#define ZERO _mm256_setzero_si256
#endif

__attribute__((noinline)) static uint64_t sum(const uint8_t *s, size_t n) {
    V a = ZERO(), b = ZERO(), c = ZERO(), d = ZERO();
    for (size_t i = 0; i + 4 * WIDTH <= n; i += 4 * WIDTH) {
        a = ADD(a, LOAD(s + i));
        b = ADD(b, LOAD(s + i + WIDTH));
        c = ADD(c, LOAD(s + i + 2 * WIDTH));
        d = ADD(d, LOAD(s + i + 3 * WIDTH));
    }
    V t = ADD(ADD(a, b), ADD(c, d));
    uint8_t lanes[WIDTH];
    __builtin_memcpy(lanes, &t, WIDTH);
    uint64_t r = 0;
    for (int l = 0; l < WIDTH; l++) r += lanes[l];
    return r;
}

__attribute__((noinline)) static uint64_t cmp(const uint8_t *s, size_t n, uint8_t tag) {
    V t = SPLAT((char)tag);
    uint64_t bits = 0;
    for (size_t i = 0; i + 4 * WIDTH <= n; i += 4 * WIDTH) {
        uint64_t x = MASK(EQ(LOAD(s + i), t));
        uint64_t y = MASK(EQ(LOAD(s + i + WIDTH), t));
        uint64_t z = MASK(EQ(LOAD(s + i + 2 * WIDTH), t));
        uint64_t w = MASK(EQ(LOAD(s + i + 3 * WIDTH), t));
        bits |= (x | y) | (z | w);
    }
    return bits;
}

static int64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: simd <size> <off> <reps> <kernel>\n");
        return 2;
    }
    size_t size = strtoull(argv[1], 0, 10), off = strtoull(argv[2], 0, 10);
    long reps = atol(argv[3]);
    int kernel = atoi(argv[4]);
    uint8_t *buf = malloc(size + 256);
    uint64_t x = 1;
    for (size_t k = 0; k < size + 256; k++) {
        x = x * 6364136223846793005ull + 1442695040888963407ull;
        buf[k] = (uint8_t)(x >> 56);
    }
    uint8_t *s = buf + ((64 - (uintptr_t)buf % 64) % 64) + off;
    uint64_t check = 0;
    int64_t t0 = now();
    for (long r = 0; r < reps; r++) {
        check += kernel == 0 ? sum(s, size) : cmp(s, size, (uint8_t)(r & 255));
        __asm__ volatile("" ::: "memory");
    }
    int64_t t1 = now();
    printf("%llu %lld\n", (unsigned long long)(check & 0xffffffffu), (long long)(t1 - t0));
    free(buf);
    return 0;
}
