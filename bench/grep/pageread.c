// pageread.c: how fast `pread` copies a file out of the page cache into buffers at each offset
// past a page boundary, in stack, heap and `mmap` memory.
//
//   cc -O2 -o pageread pageread.c && taskset -c 14 ./pageread FILE
//
// Reads FILE (cached: read it once first) 64 KiB a call from offset 0 into each buffer, the best
// of five passes, and prints GB/s. On AMD Zen 3 a buffer 1 to 31 bytes past a page boundary
// is copied at a tenth of the speed of the others (results.md, "A read buffer just past a page
// boundary"); glibc's `malloc` puts a block of 128 KiB or more at page + 16.
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define CHUNK 65536

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static void run(const char *what, int fd, char *b) {
    double best = 1e9;
    size_t total = 0;
    for (int pass = 0; pass < 5; pass++) {
        double t = now();
        off_t at = 0;
        ssize_t n;
        total = 0;
        while ((n = pread(fd, b, CHUNK, at)) > 0) {
            at += n;
            total += n;
        }
        double d = now() - t;
        if (d < best) best = d;
    }
    printf("| %s | %lu | %.2f |\n", what, (unsigned long)b & 4095, total / best / 1e9);
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    int fd = open(argv[1], O_RDONLY);
    if (fd < 0) return 2;
    static const int offsets[] = {0, 1, 8, 16, 31, 32, 64, 2048};
    char stack[CHUNK + 8192];
    memset(stack, 1, sizeof stack);
    char *s = (char *)(((unsigned long)stack + 4095) & ~4095UL);
    char *h = aligned_alloc(4096, CHUNK + 8192);
    char *m = mmap(NULL, 1 << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    char *big = malloc(1 << 20);
    if (!h || m == MAP_FAILED || !big) return 2;
    memset(h, 1, CHUNK + 8192);
    memset(m, 1, 1 << 20);
    memset(big, 1, 1 << 20);
    printf("| buffer | page offset | GB/s |\n|---|---:|---:|\n");
    char what[64];
    for (unsigned k = 0; k < sizeof offsets / sizeof *offsets; k++) {
        snprintf(what, sizeof what, "stack + %d", offsets[k]);
        run(what, fd, s + offsets[k]);
    }
    run("heap (`aligned_alloc`) + 0", fd, h);
    run("heap (`aligned_alloc`) + 16", fd, h + 16);
    run("`mmap` + 0", fd, m);
    run("`mmap` + 16", fd, m + 16);
    run("`malloc(1 MiB)`", fd, big);
    return 0;
}
