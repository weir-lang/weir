// opens.c: what opening every path of a tree costs by each of the two calls the tools use.
//
//   find . -mindepth 1 \( -type f -o -type d \) | ./opens [THREADS]
//
// Reads paths on standard input and opens and closes each one, relative to the working
// directory, on THREADS threads (1 unless given) that take every THREADS-th path: once with
// `openat` (ripgrep's, bgrep's and GNU grep's call, and std::fs's for one name beneath a
// directory it holds) and once with `openat2(RESOLVE_BENEATH)` (std::fs's for a path of more
// than one name, which it keeps beneath its directory). Prints a line per call: its name, the
// threads, the paths opened, wall and CPU milliseconds and voluntary context switches. On a
// plain kernel the two calls are within a few percent; a host that hands `openat2` to a
// supervisor (a seccomp filter with a user notifier, as some sandboxes install) shows one
// context switch a call, and the difference is what a Weir program pays per such open there
// that the other tools do not.
#define _GNU_SOURCE
#include <fcntl.h>
#include <linux/openat2.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

static char **paths;
static size_t count;
static int root;
static int threads = 1;
static int beneath;

struct share {
    int first;
    size_t opened;
};

static double wall_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}

static double cpu_ms(const struct rusage *r) {
    return (r->ru_utime.tv_sec + r->ru_stime.tv_sec) * 1e3 + (r->ru_utime.tv_usec + r->ru_stime.tv_usec) * 1e-3;
}

static void *open_share(void *arg) {
    struct share *s = arg;
    for (size_t i = s->first; i < count; i += threads) {
        const char *p = paths[i];
        int fd;
        if (beneath) {
            struct open_how how;
            memset(&how, 0, sizeof how);
            how.flags = O_RDONLY | O_CLOEXEC | O_NOCTTY;
            how.resolve = RESOLVE_BENEATH;
            fd = (int)syscall(SYS_openat2, root, p, &how, sizeof how);
        } else {
            fd = openat(root, p, O_RDONLY | O_CLOEXEC | O_NOCTTY);
        }
        if (fd >= 0) {
            s->opened++;
            close(fd);
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc > 1) threads = atoi(argv[1]);
    if (threads < 1 || threads > 256) return 2;
    size_t cap = 0, len = 0;
    char *line = NULL;
    ssize_t k;
    while ((k = getline(&line, &len, stdin)) > 0) {
        if (line[k - 1] == '\n') line[k - 1] = '\0';
        if (count == cap) {
            cap = cap ? 2 * cap : 1024;
            paths = realloc(paths, cap * sizeof *paths);
            if (!paths) return 2;
        }
        paths[count++] = strdup(line[0] == '.' && line[1] == '/' ? line + 2 : line);
    }
    root = open(".", O_RDONLY | O_DIRECTORY);
    if (root < 0) return 2;
    for (beneath = 0; beneath < 2; beneath++) {
        struct share shares[256];
        pthread_t ids[256];
        struct rusage before, after;
        getrusage(RUSAGE_SELF, &before);
        double start = wall_ms();
        for (int t = 0; t < threads; t++) {
            shares[t] = (struct share){t, 0};
            if (pthread_create(&ids[t], NULL, open_share, &shares[t]) != 0) return 2;
        }
        size_t opened = 0;
        for (int t = 0; t < threads; t++) {
            pthread_join(ids[t], NULL);
            opened += shares[t].opened;
        }
        double wall = wall_ms() - start;
        getrusage(RUSAGE_SELF, &after);
        printf("%s %d %zu %.1f %.1f %ld\n", beneath ? "openat2-beneath" : "openat", threads, opened, wall,
               cpu_ms(&after) - cpu_ms(&before), after.ru_nvcsw - before.ru_nvcsw);
    }
    return 0;
}
