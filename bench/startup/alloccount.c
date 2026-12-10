// An LD_PRELOAD counter of the malloc family (malloc, calloc, realloc and the aligned ones):
// writes `allocs: N` to stderr at exit or `_exit`. glibc only: it forwards to `__libc_malloc` and
// its siblings, so it allocates nothing itself.
#define _GNU_SOURCE
#include <stddef.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);

static long count;

static void note(void) { __atomic_add_fetch(&count, 1, __ATOMIC_RELAXED); }

void *malloc(size_t n) {
  note();
  return __libc_malloc(n);
}

void *calloc(size_t n, size_t size) {
  note();
  return __libc_calloc(n, size);
}

void *realloc(void *p, size_t n) {
  note();
  return __libc_realloc(p, n);
}

void *memalign(size_t align, size_t n) {
  note();
  return __libc_memalign(align, n);
}

void *aligned_alloc(size_t align, size_t n) { return memalign(align, n); }

void *valloc(size_t n) { return memalign(4096, n); }

int posix_memalign(void **p, size_t align, size_t n) {
  *p = memalign(align, n);
  return *p ? 0 : 12;
}

static void dump(void) {
  char b[64];
  int k = snprintf(b, sizeof b, "allocs: %ld\n", count);
  if (k > 0) (void)write(2, b, (size_t)k);
}

__attribute__((destructor)) static void at_exit(void) { dump(); }

void _exit(int status) {
  dump();
  syscall(SYS_exit_group, status);
  for (;;) {}
}
