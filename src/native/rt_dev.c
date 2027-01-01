/* rt_dev.c — real I/O backend for the native runtime (decision 390).
 * Interface: rt_dev.h. Design and rejected alternatives: docs/systems.md §11.12. Each worker is
 * used by one thread at a time (the thread that attached it); the only locks are the file pool's
 * (its job queue, and each worker's list of posted completions, decision 4134) and LIST's (one
 * per descriptor number, `g_list_locks`). Out-of-memory in the device's own tables aborts; a
 * failing io_uring_enter aborts too, because a published SQE the kernel never consumed cannot be
 * reported safely.
 *
 * Linux has two backends, io_uring and epoll; macOS has one, kqueue, which runs the epoll backend's
 * readiness engine (its fd wait lists, timer heap and file pool) behind `rd_open`, `rd_register`,
 * `rd_wait` and `rd_event`, and wakes and cancels through a pipe where Linux has an eventfd
 * (`wake_make`). Every errno the device answers is the host's. */
#define _GNU_SOURCE
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif
#include "rt_dev.h"

#if !defined(__linux__) && !defined(__APPLE__)
#error "rt_dev.c runs on Linux (io_uring, epoll) and macOS (kqueue)"
#endif

#include <arpa/inet.h>
#include <assert.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__linux__)
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/io_uring.h>
#include <linux/openat2.h>
#include <linux/seccomp.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/sysmacros.h>
#include <sys/vfs.h>
#else
#include <sys/event.h>
#include <sys/mount.h>
#include <sys/param.h>
#include <sys/time.h>
#endif

#define URING_ENTRIES 1024u
#define ENTRY_CHUNK 64
#define WAKE_KEY ((UINT64_C(1) << 63) | 1)
#define DEADLINE_KEY ((UINT64_C(1) << 63) | 3)
#define CANCEL_TAG ((UINT64_C(1) << 63) | 2)
#define LINK_TAG ((UINT64_C(1) << 63) | 4)
#define EP_WAKE UINT64_MAX

enum { BACKEND_NONE, BACKEND_URING, BACKEND_EPOLL, BACKEND_KQUEUE };

/* The readiness engine's event bits (epoll's or kqueue's, `rd_event`): epoll's own numbers on
 * Linux. IN and OUT are poll's on both, so a POLL's mask is waited on as it is. RD_BASE is what an
 * fd's first registration asks for: on Linux both directions, edge-triggered, and the peer's
 * shutdown; on macOS nothing more than its waiters ask, since a kqueue refuses a direction some
 * descriptors lack (EVFILT_WRITE on a pipe's read end once its writer is gone). */
#if defined(__linux__)
enum { RD_IN = EPOLLIN, RD_OUT = EPOLLOUT, RD_ERR = EPOLLERR, RD_HUP = EPOLLHUP, RD_RDHUP = EPOLLRDHUP };
#define RD_BASE ((uint32_t)(EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET))
#define RD_WAIT_CALL "epoll_wait"
#else
enum { RD_IN = POLLIN, RD_OUT = POLLOUT, RD_ERR = POLLERR, RD_HUP = POLLHUP, RD_RDHUP = 0x2000 };
#define RD_BASE 0u
#define RD_WAIT_CALL "kevent"
#endif

/* Kinds of pending entry. K_STEP: a readiness-backend op (epoll, kqueue) waiting on an fd. K_TIMER:
 * a readiness-backend TIMEOUT (no fd: a timer still runs when descriptors run out).
 * K_UCONNECT, K_UTIMEOUT and K_UOP: io_uring ops whose completion needs the entry (the socket, the
 * timespec the kernel still reads, the operands of a POLL or of an op with a deadline). K_UPOLL: an op
 * run by its call once the ring says its fd is ready: a SEND_TO or RECV_FROM, since the kernel's own
 * ops of a message write to its header for as long as they wait, and a RECV, SEND or POLL of a
 * child's descriptor or pipe, which the kernel's refuse. Every other io_uring op needs no entry. */
enum { K_STEP = 1, K_TIMER, K_UCONNECT, K_UTIMEOUT, K_UOP, K_UPOLL };

/* A socket address as the kernel takes and gives it. */
typedef union {
  struct sockaddr any;
  struct sockaddr_in v4;
  struct sockaddr_in6 v6;
} SysAddr;

typedef struct Entry Entry;
struct Entry {
  uint64_t key;
  WeirDevOp op;
  int kind;
  int fd;               /* the fd the entry waits on; CONNECT: its socket */
  uint32_t wait;        /* RD_ events the entry waits for */
  int started;          /* CONNECT: socket made and connect issued */
  int linked;           /* on its fd's wait list */
  int timed;            /* on the worker's deadline heap; io_uring: a linked timeout ends it */
  int asked;            /* io_uring: its cancel was requested */
  Entry *hnext;         /* key bucket chain */
  Entry *wnext, *wprev; /* the fd's wait list */
  Entry *fnext;         /* free list */
  SysAddr sa;           /* CONNECT: where to, which the kernel still reads */
  socklen_t salen;
  struct timespec ts;
  /* On the worker's deadline heap (`timed`): */
  int64_t due;          /* CLOCK_MONOTONIC deadline, ns */
  uint64_t seq;         /* submission order, which breaks deadline ties */
  uint32_t heap_at;     /* index in the heap */
};

/* An entry of `op` under `key`, the rest zero. What is copied into it is not zeroed first: every call on
 * a socket makes one. */
static inline void entry_of(Entry *e, uint64_t key, const WeirDevOp *op) {
  e->key = key;
  e->op = *op;
  memset(&e->kind, 0, sizeof *e - offsetof(Entry, kind));
}

/* An fd's registration on one worker's epoll set or kqueue: edge-triggered and kept between ops, so
 * an op on a registered fd costs no epoll_ctl or kevent. `ready` is what the fd's edges have
 * reported since an attempt last found it missing (EAGAIN, or a short recv): a submit skips the
 * attempt while what it needs is missing, and waits for the next edge. */
typedef struct {
  Entry *head;    /* entries waiting on this fd */
  uint32_t reg;   /* RD_ events registered for this fd; 0: none */
  uint32_t ready; /* events reported and not since found missing */
  uint32_t gen;   /* the fd's close generation when `reg` was registered */
} Watch;

#if defined(__linux__)
typedef struct {
  int fd;
  uint8_t *sq_map, *cq_map;
  size_t sq_len, cq_len, sqes_len;
  struct io_uring_sqe *sqes;
  uint32_t *sq_head, *sq_tail, *sq_array;
  uint32_t *sq_flags;
  uint32_t *cq_head, *cq_tail;
  struct io_uring_cqe *cqes;
  uint32_t sq_entries, cq_mask;
  uint32_t local_tail;
  uint32_t pending; /* published SQEs the kernel has not consumed yet */
  Entry *again;     /* the K_UPOLL entries to poll for anew, by `fnext` */
} Uring;
#endif

typedef struct Job Job;

typedef struct {
  int live;       /* the fields below that start nonzero are set: by the slot's first ensure() */
  int err;        /* setup failure kept for every later ensure(), positive errno; never exhaustion */
  int ready;
  int efd;        /* wake descriptor (`wake_make`): created by ensure() on first use; -1 before */
  int epfd;       /* the readiness backend's epoll or kqueue instance */
#if defined(__linux__)
  Uring u;        /* io_uring backend */
#endif
  int wake_armed; /* io_uring: a READ on efd is in the ring */
  int woke;       /* a wake completed since the last reap returned */
  struct timespec deadline_ts; /* io_uring: the absolute IORING_OP_TIMEOUT a bounded reap armed */
  int64_t deadline_at;         /* io_uring: that timeout's deadline (monotonic ns) while in the ring; 0 none */
  int sleeping;   /* atomic: the owner is in a reap wait and no wake is written yet: a wake must write */
  uint64_t wake_buf;
  /* pending entries: chunked pool (addresses stay fixed; io_uring holds pointers into them) */
  Entry *free;
  Entry **chunks;
  uint32_t nchunks, chunk_cap;
  /* key -> entry */
  Entry **bucket;
  uint32_t nb, nent;
  /* fd -> epoll wait list */
  Watch *watch;
  uint32_t wcap;
  /* completions, a ring buffer */
  WeirDevCqe *cq;
  uint32_t cq_cap, cq_head, cq_len;
  /* the last wait's events, each read by `rd_event` */
#if defined(__linux__)
  struct epoll_event ev[64];
#else
  struct kevent ev[64];
#endif
  /* the readiness backends' deadlines, a TIMEOUT's or a wait's: a binary min-heap of `timed`
   * entries by (due, seq) */
  Entry **timers;
  uint32_t ntimers, timer_cap;
  uint64_t timer_seq;
  /* the file pool's completions for this worker, oldest first, under `posted_lock`; `nposted`
   * (atomic) counts them, so a reap with none takes no lock */
  pthread_mutex_t posted_lock;
  Job *posted_head, *posted_tail;
  int64_t nposted;
} Worker;

/* Written once by the first worker to start (`ensure`), concurrently with other workers' starts. */
static int g_backend;
static int g_nworkers;
static Worker *g_workers;
/* The workers, all zero until each one's first use: a program that never uses the device touches
 * none of the table's pages (a facility is paid for at first use). */
static Worker g_table[WEIR_DEV_MAX_WORKERS];

static int backend(void) { return __atomic_load_n(&g_backend, __ATOMIC_ACQUIRE); }

/* ---- memory and errors ---- */

static void oom(void) {
  fputs("rt_dev: out of memory\n", stderr);
  abort();
}

static void *xcalloc(size_t n, size_t sz) {
  void *p = calloc(n, sz);
  if (!p) oom();
  return p;
}

static void *xrealloc(void *p, size_t sz) {
  void *q = realloc(p, sz);
  if (!q) oom();
  return q;
}

static void fatal(const char *what, int err) {
  fprintf(stderr, "rt_dev: %s: %s\n", what, err ? strerror(err) : "no progress");
  abort();
}

/* ---- the two parts of this file ----
 *
 * A library written in Weir may give either (selfhost/rt/, `weirc --library`): with
 * WEIR_DEV_REACTOR defined the reactors and the file pool are left out, with WEIR_DEV_FILES the
 * file ops and confinement. These are what each asks of the other. */

/* A file op as its blocking call, its path operands copied NUL-terminated (at `buf[len]`,
 * `buf2[len2]`): 1 done (*val the result), -1 failed (*val the errno). */
int weir_dev_fs_run(const WeirDevOp *op, int64_t *val);
/* CLOSE of any descriptor, its data brought to the device first under `sync`: 0 or an errno. */
int weir_dev_fs_close(int fd, int sync);
/* One READ_AT or WRITE_AT: the bytes moved, or -errno. */
int64_t weir_dev_fs_at(const WeirDevOp *op);
/* Whether `fd` is a child descriptor or the end of a child's pipe: 0 for neither. */
int weir_dev_child(int fd);
/* One RECV or SEND of such a descriptor, which never blocks: what it answers, or -errno, -EAGAIN
 * where it would wait and -ENOTSOCK for any other. */
int64_t weir_dev_child_io(const WeirDevOp *op);
/* Whether an RECV of the child `fd` that found it ready to read would be answered: the end of a pipe
 * of its is no record. */
int weir_dev_child_ready(int fd);
/* Closes `fd` and counts it closed; how often a descriptor of its number was. */
int weir_dev_close(int fd);
uint32_t weir_dev_closes(int fd);
/* Has every worker run on epoll: 0 where one runs on io_uring already. */
int weir_dev_pin_epoll(void);

#if defined(WEIR_DEV_FILES)
/* What that library asks of this build: the machine as ELF numbers it, 0 for one whose system calls
 * it does not know, and whether ThreadSanitizer is in it, under which no file is mapped. */
uint32_t rt_dev_machine(void) {
#if defined(__x86_64__)
  return 62;
#elif defined(__aarch64__)
  return 183;
#else
  return 0;
#endif
}

uint8_t rt_dev_tsan(void) {
#if defined(__has_feature)
#if __has_feature(thread_sanitizer)
  return 1;
#endif
#endif
  return 0;
}

/* Starts a process in this one's memory, which waits until it runs its program or ends: `run(with)`
 * on the stack that ends at `stack`, its pidfd at `*to`. Its number, or an errno below 0. */
#if defined(__linux__)
int64_t rt_process_start(char *stack, int *to, int (*run)(void *), void *with) {
  int r = clone(run, stack, CLONE_VM | CLONE_VFORK | 0x1000 | SIGCHLD, with, to);
  return r < 0 ? -errno : r;
}
#endif
#endif

#if defined(WEIR_DEV_REACTOR)
/* The words of an epoll_event, which is packed on x86-64 alone. */
size_t rt_epoll_event_words(void) { return sizeof(struct epoll_event) / 4; }
#endif

#if !defined(WEIR_DEV_REACTOR)
static struct timespec ns_to_ts(int64_t ns) {
  struct timespec ts = {.tv_sec = ns / 1000000000, .tv_nsec = ns % 1000000000};
  return ts;
}

/* ---- completions ---- */

static void cq_push(Worker *w, uint64_t key, int64_t ok, int64_t val) {
  if (w->cq_len == w->cq_cap) {
    uint32_t nc = w->cq_cap ? 2 * w->cq_cap : 256;
    WeirDevCqe *nq = xcalloc(nc, sizeof *nq);
    for (uint32_t i = 0; i < w->cq_len; i++) nq[i] = w->cq[(w->cq_head + i) & (w->cq_cap - 1)];
    free(w->cq);
    w->cq = nq;
    w->cq_cap = nc;
    w->cq_head = 0;
  }
  WeirDevCqe *c = &w->cq[(w->cq_head + w->cq_len) & (w->cq_cap - 1)];
  c->key = key;
  c->ok = ok;
  c->val = val;
  w->cq_len++;
}

static int cq_drain(Worker *w, WeirDevCqe *out, int max) {
  uint32_t n = w->cq_len < (uint32_t)max ? w->cq_len : (uint32_t)max;
  for (uint32_t i = 0; i < n; i++) out[i] = w->cq[(w->cq_head + i) & (w->cq_cap - 1)];
  w->cq_head = (w->cq_head + n) & (w->cq_cap - 1);
  w->cq_len -= n;
  return (int)n;
}

/* ---- entry pool, key table, fd wait lists ---- */

static Entry *entry_alloc(Worker *w) {
  if (!w->free) {
    if (w->nchunks == w->chunk_cap) {
      w->chunk_cap = w->chunk_cap ? 2 * w->chunk_cap : 16;
      w->chunks = xrealloc(w->chunks, w->chunk_cap * sizeof *w->chunks);
    }
    Entry *c = xcalloc(ENTRY_CHUNK, sizeof *c);
    w->chunks[w->nchunks++] = c;
    for (int i = 0; i < ENTRY_CHUNK; i++) c[i].fnext = i + 1 < ENTRY_CHUNK ? &c[i + 1] : w->free;
    w->free = &c[0];
  }
  Entry *e = w->free;
  w->free = e->fnext;
  memset(e, 0, sizeof *e);
  return e;
}

static void entry_free(Worker *w, Entry *e) {
  e->fnext = w->free;
  w->free = e;
}

static uint32_t hslot(uint64_t key, uint32_t mask) {
  return (uint32_t)((key * UINT64_C(0x9E3779B97F4A7C15)) >> 32) & mask;
}

static void hash_grow(Worker *w) {
  uint32_t nb = w->nb ? 2 * w->nb : 64;
  Entry **nbk = xcalloc(nb, sizeof *nbk);
  for (uint32_t s = 0; s < w->nb; s++) {
    Entry *e = w->bucket[s];
    while (e) {
      Entry *next = e->hnext;
      uint32_t t = hslot(e->key, nb - 1);
      e->hnext = nbk[t];
      nbk[t] = e;
      e = next;
    }
  }
  free(w->bucket);
  w->bucket = nbk;
  w->nb = nb;
}

static void hash_insert(Worker *w, Entry *e) {
  if (w->nent >= w->nb) hash_grow(w);
  uint32_t s = hslot(e->key, w->nb - 1);
  e->hnext = w->bucket[s];
  w->bucket[s] = e;
  w->nent++;
}

static Entry *hash_find(Worker *w, uint64_t key) {
  if (!w->nb) return NULL;
  for (Entry *e = w->bucket[hslot(key, w->nb - 1)]; e; e = e->hnext)
    if (e->key == key) return e;
  return NULL;
}

static void hash_remove(Worker *w, Entry *e) {
  Entry **p = &w->bucket[hslot(e->key, w->nb - 1)];
  while (*p != e) p = &(*p)->hnext;
  *p = e->hnext;
  w->nent--;
}

static Watch *watch_of(Worker *w, int fd) {
  assert(fd >= 0);
  if ((uint32_t)fd >= w->wcap) {
    uint32_t nc = w->wcap ? w->wcap : 64;
    while (nc <= (uint32_t)fd) nc *= 2;
    w->watch = xrealloc(w->watch, nc * sizeof *w->watch);
    memset(&w->watch[w->wcap], 0, (nc - w->wcap) * sizeof *w->watch);
    w->wcap = nc;
  }
  return &w->watch[fd];
}

static void wl_push(Worker *w, Entry *e) {
  Watch *wt = watch_of(w, e->fd);
  e->wprev = NULL;
  e->wnext = wt->head;
  if (wt->head) wt->head->wprev = e;
  wt->head = e;
  e->linked = 1;
}

static void wl_unlink(Worker *w, Entry *e) {
  Watch *wt = &w->watch[e->fd];
  if (e->wprev) e->wprev->wnext = e->wnext;
  else wt->head = e->wnext;
  if (e->wnext) e->wnext->wprev = e->wprev;
  e->linked = 0;
}

/* ---- fd close generations (epoll) ---- */

/* A close drops the fd from every epoll set, so one worker's registration of an fd is stale once
 * the fd was closed by any worker (a task's fd moves with it when another worker steals the task).
 * Every close of an op's fd bumps its generation, and a worker trusts a registration only at the
 * generation it made it at. */
enum { FDGEN_CHUNK = 4096, FDGEN_CHUNKS = 1 << 16 };
static uint32_t *g_fdgen[FDGEN_CHUNKS];

/* The cell of `fd` in `table`, a table of FDGEN_CHUNKS chunks of FDGEN_CHUNK cells, each chunk
 * made at its first use. */
static uint32_t *fd_cell(uint32_t **table, int fd) {
  uint32_t c = (uint32_t)fd / FDGEN_CHUNK;
  if (c >= FDGEN_CHUNKS) fatal("fd past the generation table", 0);
  uint32_t *p = __atomic_load_n(&table[c], __ATOMIC_ACQUIRE);
  if (!p) {
    uint32_t *fresh = xcalloc(FDGEN_CHUNK, sizeof *fresh);
    if (__atomic_compare_exchange_n(&table[c], &p, fresh, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
      p = fresh;
    } else {
      free(fresh);
    }
  }
  return &p[(uint32_t)fd % FDGEN_CHUNK];
}

static uint32_t *fdgen_at(int fd) { return fd_cell(g_fdgen, fd); }

uint32_t weir_dev_closes(int fd) { return __atomic_load_n(fdgen_at(fd), __ATOMIC_ACQUIRE); }

/* A generation is odd while its number is a socket of datagrams, which `fd_is_datagrams` makes it
 * before anyone else has the number and a close undoes. */
static int fd_datagrams(int fd) { return (int)(__atomic_load_n(fdgen_at(fd), __ATOMIC_ACQUIRE) & 1); }

static void fd_is_datagrams(int fd) { __atomic_fetch_or(fdgen_at(fd), 1, __ATOMIC_ACQ_REL); }

int weir_dev_close(int fd) {
  uint32_t *g = fdgen_at(fd);
  __atomic_add_fetch(g, 2 - (__atomic_load_n(g, __ATOMIC_ACQUIRE) & 1), __ATOMIC_ACQ_REL);
  return close(fd);
}

/* ---- wake descriptors ----
 *
 * A worker's wake (`weir_dev_wake`) and a `weir_dev_run_in` cancel request are each a descriptor
 * that a post makes readable until it is drained, however many posts came: Linux's eventfd, whose
 * counter holds them; on macOS, which has no eventfd, a pipe's read end, its write end kept (+ 1)
 * in `g_wake_peer` under the read end's number, both non-blocking (a post to a full pipe finds it
 * readable already). A cancel descriptor is never drained, so a request stays seen. */
#if defined(__APPLE__)
static uint32_t *g_wake_peer[FDGEN_CHUNKS];

/* Makes `fd` close-on-exec and non-blocking, as Linux's SOCK_ and EFD_ flags do at its creation:
 * `fd`, or -1 with errno and `fd` closed. */
static int fd_own(int fd) {
  if (fd < 0) return -1;
  int fl = fcntl(fd, F_GETFL);
  if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0 || fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) < 0) {
    int err = errno;
    close(fd);
    errno = err;
    return -1;
  }
  return fd;
}
#endif

/* A new wake descriptor, or -errno. */
static int wake_make(void) {
#if defined(__linux__)
  int fd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
  return fd < 0 ? -errno : fd;
#else
  int p[2];
  if (pipe(p) < 0) return -errno;
  if (fd_own(p[0]) < 0) {
    int err = errno;
    close(p[1]);
    return -err;
  }
  if (fd_own(p[1]) < 0) {
    int err = errno;
    close(p[0]);
    return -err;
  }
  /* Published before the read end is handed out, so a poster reads it after. */
  __atomic_store_n(fd_cell(g_wake_peer, p[0]), (uint32_t)p[1] + 1, __ATOMIC_RELEASE);
  return p[0];
#endif
}

/* Makes wake descriptor `fd` readable, from any thread. */
static void wake_post(int fd) {
#if defined(__linux__)
  uint64_t one = 1;
#else
  uint8_t one = 1;
  fd = (int)__atomic_load_n(fd_cell(g_wake_peer, fd), __ATOMIC_ACQUIRE) - 1;
#endif
  /* EAGAIN means readable already. EINTR would lose the one post allowed by the handshake. */
  while (write(fd, &one, sizeof one) < 0 && errno == EINTR) {}
}

/* Takes every post off wake descriptor `fd`. */
static void wake_drain(int fd) {
#if defined(__linux__)
  uint64_t junk;
  (void)read(fd, &junk, sizeof junk);
#else
  uint8_t junk[64];
  while (read(fd, junk, sizeof junk) == (ssize_t)sizeof junk) {
  }
#endif
}

/* Closes wake descriptor `fd`, which no thread posts to or waits on any more. */
static void wake_close(int fd) {
#if defined(__APPLE__)
  uint32_t peer = __atomic_exchange_n(fd_cell(g_wake_peer, fd), 0, __ATOMIC_ACQ_REL);
  if (peer) close((int)peer - 1);
#endif
  close(fd);
}

/* ---- the readiness backend's kernel: epoll on Linux, kqueue on macOS ---- */

/* `ns` (positive) in milliseconds, rounded up so a wait never ends early, at most INT32_MAX. */
static int ns_to_ms(int64_t ns) {
  int64_t ms = ns / 1000000 + (ns % 1000000 != 0);
  return ms > INT32_MAX ? INT32_MAX : (int)ms;
}

/* Makes the worker's epoll or kqueue instance with its wake descriptor registered, level-triggered:
 * 0 or errno. */
static int rd_open(Worker *w) {
#if defined(__linux__)
  w->epfd = epoll_create1(EPOLL_CLOEXEC);
  if (w->epfd < 0) return errno;
  struct epoll_event ee;
  memset(&ee, 0, sizeof ee);
  ee.events = EPOLLIN;
  ee.data.u64 = EP_WAKE;
  int bad = epoll_ctl(w->epfd, EPOLL_CTL_ADD, w->efd, &ee) < 0;
#else
  w->epfd = kqueue();
  if (w->epfd < 0) return errno;
  struct kevent k;
  EV_SET(&k, (uintptr_t)w->efd, EVFILT_READ, EV_ADD, 0, 0, NULL);
  int bad = fcntl(w->epfd, F_SETFD, FD_CLOEXEC) < 0 || kevent(w->epfd, &k, 1, NULL, 0, NULL) < 0;
#endif
  if (bad) {
    int err = errno;
    close(w->epfd);
    w->epfd = -1;
    return err;
  }
  return 0;
}

/* Registers `want` (a superset of `reg`, what the fd had registered; 0: nothing) for `fd`: 0 or
 * errno. */
static int rd_register(Worker *w, int fd, uint32_t reg, uint32_t want) {
#if defined(__linux__)
  struct epoll_event ee;
  memset(&ee, 0, sizeof ee);
  ee.events = want;
  ee.data.u64 = (uint64_t)fd;
  int op = reg == 0 ? EPOLL_CTL_ADD : EPOLL_CTL_MOD;
  if (epoll_ctl(w->epfd, op, fd, &ee) < 0) {
    /* Registered under a generation this worker never saw (a close that bypassed the device). */
    if (op != EPOLL_CTL_ADD || errno != EEXIST || epoll_ctl(w->epfd, EPOLL_CTL_MOD, fd, &ee) < 0) return errno;
  }
  return 0;
#else
  /* Each direction its own filter, edge-triggered as EPOLLET (EV_CLEAR), added once a waiter needs
   * it; adding one again only changes it. A receipt for each change reports its error. */
  struct kevent k[2], got[2];
  int n = 0;
  uint32_t add = want & ~reg;
  if (add & RD_IN) EV_SET(&k[n++], (uintptr_t)fd, EVFILT_READ, EV_ADD | EV_CLEAR | EV_RECEIPT, 0, 0, NULL);
  if (add & RD_OUT) EV_SET(&k[n++], (uintptr_t)fd, EVFILT_WRITE, EV_ADD | EV_CLEAR | EV_RECEIPT, 0, 0, NULL);
  if (n == 0) return 0;
  struct timespec none = {0, 0};
  int r = kevent(w->epfd, k, n, got, n, &none);
  if (r < 0) return errno;
  for (int i = 0; i < r; i++) {
    if ((got[i].flags & EV_ERROR) && got[i].data != 0) return (int)got[i].data;
  }
  return 0;
#endif
}

/* Waits up to `ns` nanoseconds (-1: no limit; 0: not at all) for events on the worker's instance:
 * their count, each read by `rd_event`, or -1 and errno. */
static int rd_wait(Worker *w, int64_t ns) {
#if defined(__linux__)
  /* `epoll_wait` counts milliseconds: a wait with an end is one for the epoll instance itself, which
   * reads as ready while it has an event. */
  if (ns > 0) {
    struct pollfd p = {w->epfd, POLLIN, 0};
    struct timespec ts = ns_to_ts(ns);
    if (ppoll(&p, 1, &ts, NULL) < 0) {
      /* `ppoll` refuses even one descriptor under a limit of none (`RLIMIT_NOFILE` 0). */
      return errno == EINVAL ? epoll_wait(w->epfd, w->ev, 64, ns_to_ms(ns)) : -1;
    }
  }
  return epoll_wait(w->epfd, w->ev, 64, ns < 0 ? -1 : 0);
#else
  /* A day at most a wait: the caller waits again until its deadline. */
  const int64_t most = INT64_C(86400) * 1000000000;
  struct timespec ts = ns_to_ts(ns < 0 || ns > most ? most : ns);
  return kevent(w->epfd, NULL, 0, w->ev, 64, ns < 0 ? NULL : &ts);
#endif
}

typedef struct {
  uint64_t fd; /* EP_WAKE for the worker's wake */
  uint32_t bits;
  int error; /* a socket error delivered with the event rather than left for SO_ERROR */
} ReadyEvent;

static ReadyEvent rd_event(const Worker *w, int i) {
#if defined(__linux__)
  return (ReadyEvent){w->ev[i].data.u64, w->ev[i].events, 0};
#else
  const struct kevent *k = &w->ev[i];
  int rd = k->filter == EVFILT_READ;
  if (rd && (int)k->ident == w->efd) return (ReadyEvent){EP_WAKE, RD_IN, 0};
  uint32_t ev = rd ? RD_IN : RD_OUT;
  if (k->flags & EV_EOF) ev |= rd ? RD_RDHUP : RD_HUP;
  int err = (k->flags & EV_ERROR) ? (int)k->data : (k->flags & EV_EOF) ? (int)k->fflags : 0;
  if (err) ev |= RD_ERR;
  return (ReadyEvent){k->ident, ev, err};
#endif
}

/* Makes the fd's registration current: forgotten if the fd was closed since, then widened to what
 * its waiters wait for. Never narrowed: an fd without waiters stays registered. Returns 0 or errno. */
static int watch_sync(Worker *w, int fd) {
  Watch *wt = watch_of(w, fd);
  uint32_t g = __atomic_load_n(fdgen_at(fd), __ATOMIC_ACQUIRE);
  if (wt->gen != g) {
    wt->gen = g;
    wt->reg = 0;
    wt->ready = 0;
  }
  uint32_t want = RD_BASE;
  for (Entry *e = wt->head; e; e = e->wnext) want |= e->wait;
  if ((want & ~wt->reg) == 0) return 0;
  want |= wt->reg;
  int err = rd_register(w, fd, wt->reg, want);
  if (err) return err;
  wt->reg = want;
  return 0;
}

/* Whether `need` is known missing on the fd: registered at its current generation, and no edge
 * reported it since an attempt last found it missing. A hang-up or an error, never cleared, answers
 * every later attempt (a recv after the peer's FIN reads 0 and raises no new edge), so it counts as
 * present: a peer that sends its last bytes and its FIN in one batch leaves `RD_IN` cleared by the
 * short read that took the bytes. */
static int watch_missing(Worker *w, int fd, uint32_t need) {
  if (fd < 0 || (uint32_t)fd >= w->wcap) return 0;
  Watch *wt = &w->watch[fd];
  uint32_t any = need | (uint32_t)(RD_HUP | RD_ERR) | (need & RD_IN ? (uint32_t)RD_RDHUP : 0);
  return (wt->reg & need) == need && wt->reg != 0 && (wt->ready & any) == 0 &&
         wt->gen == __atomic_load_n(fdgen_at(fd), __ATOMIC_ACQUIRE);
}

/* What an attempt learned about the fd's readiness: EAGAIN found `e->wait` missing, and a recv that
 * filled less than its buffer drained the socket (a later arrival raises a new edge). A child's
 * record is as short as it is, whatever else there is to read. */
static void watch_learn(Worker *w, const Entry *e, int r, int64_t val) {
  if (e->fd < 0 || (uint32_t)e->fd >= w->wcap) return;
  Watch *wt = &w->watch[e->fd];
  if (r == 0) wt->ready &= ~e->wait;
  else if (r == 1 && e->op.op == WEIR_DEV_RECV && (uint64_t)val < e->op.len && !fd_datagrams(e->fd) &&
           !weir_dev_child(e->fd))
    wt->ready &= ~(uint32_t)RD_IN;
}

static void timer_remove(Worker *w, Entry *e);

/* Removes a pending entry from the key table, its fd list or the timer heap, and frees it. Closes
 * nothing. */
static void retire(Worker *w, Entry *e) {
  if (e->linked) wl_unlink(w, e);
  if (e->timed && e->kind <= K_TIMER) timer_remove(w, e);
  hash_remove(w, e);
  entry_free(w, e);
}

/* ---- the operations, one non-blocking attempt each ---- */

/* A TCP or UDP socket (`type`), non-blocking and close-on-exec, one of IPv6 for IPv6 alone; -1 and
 * errno on failure. */
static int dev_socket(int family, int type) {
#if defined(__linux__)
  int s = socket(family, type | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
#else
  int s = fd_own(socket(family, type, 0));
#endif
  int one = 1;
  if (s >= 0 && family == AF_INET6 && setsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one) < 0) {
    int err = errno;
    close(s);
    errno = err;
    return -1;
  }
  return s;
}

/* `a` as the kernel takes it, into `*to`, and its length. */
static socklen_t addr_to_sys(const WeirDevAddr *a, SysAddr *to) {
  memset(to, 0, sizeof *to);
  if (a->family == WEIR_DEV_ADDR_IPV6) {
    to->v6.sin6_family = AF_INET6;
    to->v6.sin6_port = htons(a->port);
    to->v6.sin6_scope_id = a->scope;
    memcpy(&to->v6.sin6_addr, a->ip, 16);
    return sizeof to->v6;
  }
  to->v4.sin_family = AF_INET;
  to->v4.sin_port = htons(a->port);
  memcpy(&to->v4.sin_addr, a->ip, 4);
  return sizeof to->v4;
}

/* The kernel's `from`, into `*a`: 0, or EAFNOSUPPORT for another family's. */
static int addr_of_sys(const SysAddr *from, WeirDevAddr *a) {
  *a = (WeirDevAddr){0};
  if (from->any.sa_family == AF_INET) {
    a->family = WEIR_DEV_ADDR_IPV4;
    a->port = ntohs(from->v4.sin_port);
    memcpy(a->ip, &from->v4.sin_addr, 4);
  } else if (from->any.sa_family == AF_INET6) {
    a->family = WEIR_DEV_ADDR_IPV6;
    a->port = ntohs(from->v6.sin6_port);
    a->scope = from->v6.sin6_scope_id;
    memcpy(a->ip, &from->v6.sin6_addr, 16);
  } else {
    return EAFNOSUPPORT;
  }
  return 0;
}

/* accept(2) on listener `fd`, the connection non-blocking and close-on-exec; -1 and errno. */
static int dev_accept(int fd) {
#if defined(__linux__)
  return accept4(fd, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC);
#else
  return fd_own(accept(fd, NULL, NULL));
#endif
}

/* The address of record `buf` as one to connect or send to, `weir_dev_operand_err` having admitted
 * it, into `*to`, and its length. */
static socklen_t addr_sent(const void *buf, uint64_t len, SysAddr *to) {
  WeirDevAddr a;
  weir_dev_addr_read(buf, len, &a);
#if defined(__APPLE__)
  /* Linux takes a destination of 0.0.0.0 or :: for loopback (systems.md §11.5); BSD for the primary
   * interface's address, where a loopback socket is not. */
  if (weir_dev_addr_any(&a)) a = weir_dev_addr_loopback(a.family, a.port);
#endif
  return addr_to_sys(&a, to);
}

static int conn_socket(Entry *e) {
  e->salen = addr_sent(e->op.buf, e->op.len, &e->sa);
  int fd = dev_socket(e->sa.any.sa_family, SOCK_STREAM);
  if (fd < 0) return errno;
  e->fd = fd;
  return 0;
}

/* A listener with `backlog` on the address of `op`'s record, or with a `backlog` of 0 a UDP socket,
 * whose port others share where `share`; -1 and errno. Only a listener takes SO_REUSEADDR, over what
 * closed connections hold: with it two UDP sockets would take one port. */
static int bind_on(const WeirDevOp *op, int backlog, int share) {
  WeirDevAddr at;
  weir_dev_addr_read(op->buf, op->len, &at); /* `weir_dev_operand_err` admitted it */
  SysAddr a;
  socklen_t n = addr_to_sys(&at, &a);
  int s = dev_socket(a.any.sa_family, backlog ? SOCK_STREAM : SOCK_DGRAM);
  if (s < 0) return -1;
  int one = 1;
  if ((backlog && setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) < 0) ||
      (share && setsockopt(s, SOL_SOCKET, SO_REUSEPORT, &one, sizeof one) < 0) ||
      bind(s, &a.any, n) < 0 || (backlog && listen(s, backlog) < 0)) {
    int err = errno;
    close(s);
    errno = err;
    return -1;
  }
  if (!backlog) fd_is_datagrams(s);
  return s;
}

/* SOCKNAME: the address of `fd`'s own end (`peer` 0) or its peer's (1) as the address record
 * (systems.md §27.2, `WEIR_DEV_ADDR_FIELDS`) in `b`, its length into `*val`; ERANGE when its `cap`
 * bytes are short, once the call succeeded (the interpreter's order). */
static int sock_name(int fd, int64_t peer, void *b, uint64_t cap, int64_t *val) {
  SysAddr s;
  socklen_t n = sizeof s;
  if ((peer ? getpeername(fd, &s.any, &n) : getsockname(fd, &s.any, &n)) < 0) return errno;
  WeirDevAddr a;
  int err = addr_of_sys(&s, &a);
  if (err) return err;
  *val = (int64_t)weir_dev_addr_len(&a);
  return weir_dev_addr_write(b, cap, &a);
}

/* Whether `fd` is a socket of datagrams: 1, 0 for one of a stream, -1 and errno for none. */
static int sock_datagrams(int fd) {
  int type = 0;
  socklen_t n = sizeof type;
  if (getsockopt(fd, SOL_SOCKET, SO_TYPE, &type, &n) < 0) return -1;
  return type == SOCK_DGRAM;
}

#if defined(__APPLE__)
#define KEEP_IDLE TCP_KEEPALIVE
#else
#define KEEP_IDLE TCP_KEEPIDLE
#endif

/* SET_OPTION with `set`, else GET_OPTION: 0 and `*val`, or an errno. `weir_dev_operand_err` admitted
 * the option and its value. */
static int sock_option(int fd, int64_t opt, const int64_t *set, int64_t *val) {
  int datagrams = sock_datagrams(fd);
  if (datagrams < 0) return errno;
  if (!weir_dev_option_has(opt, datagrams)) return EOPNOTSUPP;
  static const int names[] = {0, TCP_NODELAY, SO_KEEPALIVE, SO_RCVBUF, SO_SNDBUF, SO_BROADCAST};
  int level = opt == WEIR_DEV_OPTION_NO_DELAY ? IPPROTO_TCP : SOL_SOCKET;
  int keep = opt == WEIR_DEV_OPTION_KEEP_ALIVE;
  int v = 0;
  socklen_t n = sizeof v;
  *val = 0;
  if (set) {
    int idle = (int)*set;
    v = keep ? idle != 0 : idle;
    if (setsockopt(fd, level, names[opt], &v, n) < 0) return errno;
    return keep && idle && setsockopt(fd, IPPROTO_TCP, KEEP_IDLE, &idle, n) < 0 ? errno : 0;
  }
  if (getsockopt(fd, level, names[opt], &v, &n) < 0) return errno;
  if (keep && v && getsockopt(fd, IPPROTO_TCP, KEEP_IDLE, &v, &n) < 0) return errno;
  if (opt == WEIR_DEV_OPTION_NO_DELAY || opt == WEIR_DEV_OPTION_BROADCAST) v = v != 0;
#if defined(__linux__)
  /* Linux keeps twice what it was asked for, half of it for its own records (socket(7)). */
  if (opt == WEIR_DEV_OPTION_RECV_BUFFER || opt == WEIR_DEV_OPTION_SEND_BUFFER) v /= 2;
#endif
  *val = v;
  return 0;
}

/* CLOSE, LISTEN, BIND, SHUTDOWN, SOCKNAME, the options: never block (a CLOSE that must bring a file's data to the
 * device first runs on the file pool, `pooled`). A listener's shutdown is the host's: replacing
 * its socket would silently drop other workers' pending accepts from their kernel queues. */
static int sync_step(Entry *e, int64_t *val) {
  const WeirDevOp *op = &e->op;
  int r;
  switch (op->op) {
  case WEIR_DEV_CLOSE: {
    int err = weir_dev_fs_close((int)op->fd, op->y != 0);
    *val = err;
    return err ? -1 : 1;
  }
  case WEIR_DEV_LISTEN:
    /* `weir_dev_operand_err` admitted a backlog of at least 1; the kernel caps a backlog at
     * somaxconn, so one past INT_MAX is the same request. */
    r = bind_on(op, op->x > INT_MAX ? INT_MAX : (int)op->x, op->y & WEIR_DEV_SHARE_PORT);
    break;
  case WEIR_DEV_BIND:
    r = bind_on(op, 0, op->x & WEIR_DEV_SHARE_PORT);
    break;
  case WEIR_DEV_SHUTDOWN:
    /* Linux refuses a socket of datagrams, which has no connection, and stops its reads all the
     * same. */
    if (sock_datagrams((int)op->fd) == 1) {
      *val = ENOTCONN;
      return -1;
    }
    /* `how` is 0, 1 or 2 (`weir_dev_operand_err`), SHUT_RD, SHUT_WR and SHUT_RDWR. */
    r = shutdown((int)op->fd, (int)op->x);
    break;
  case WEIR_DEV_SOCKNAME: {
    int err = sock_name((int)op->fd, op->x, op->buf, op->len, val);
    if (err) *val = err;
    return err ? -1 : 1;
  }
  case WEIR_DEV_SET_OPTION:
  case WEIR_DEV_GET_OPTION: {
    int err = sock_option((int)op->fd, op->x, op->op == WEIR_DEV_SET_OPTION ? &op->y : NULL, val);
    if (err) *val = err;
    return err ? -1 : 1;
  }
  default:
    fatal("sync_step: not a synchronous op", 0);
    return -1;
  }
  if (r < 0) {
    *val = errno;
    return -1;
  }
  *val = r;
  return 1;
}

#endif

#if !defined(WEIR_DEV_FILES)
/* ---- the file system's ops (R-Path, systems.md §11.13) ----
 *
 * Each runs as its blocking call, on the file pool (below) or on a thread with no worker
 * (`weir_dev_run`). A path is checked lexically first, in the interpreter's order
 * (src/interp/files.rs `split`), then resolved by the kernel beneath its directory: OPENAT by
 * `openat2(RESOLVE_BENEATH)` on the whole path (one name first by `openat(O_NOFOLLOW)`,
 * `fs_open_name`), the entry ops on their last component (its trailing slash kept, so the kernel
 * checks it names a directory) after opening what leads to it with
 * `openat2(O_PATH | O_DIRECTORY, RESOLVE_BENEATH)`.
 *
 * Darwin has no `openat2` (its `O_RESOLVE_BENEATH` is macOS 15's, and an older kernel ignores the
 * bit): `fs_walk` resolves a path beneath its directory a component at a time, each an `openat`
 * of one name with `O_NOFOLLOW` from the descriptor of the one before, reading each link it meets
 * (`readlinkat` on that descriptor) into the rest of the path, so no lookup ever starts from a
 * path the walk has not opened itself. A path of plain names opens in one `openat` with
 * `O_NOFOLLOW_ANY`, which fails on any link and leaves the walk to it. */

/* A path operand, copied with a NUL at `s[n]`, split at its last component: `s[0..start)` leads
 * to it, `s[start..end)` is it, and `end < n` when the path ends in `/`. */
typedef struct {
  char *s;
  size_t n, start, end;
} FsPath;

/* R-Path clause 2's lexical checks: a NUL byte is EINVAL, an empty path ENOENT, an absolute one
 * EXDEV; else 0, `p` split. */
static int fs_split(FsPath *p, char *s, size_t n) {
  if (memchr(s, 0, n)) return EINVAL;
  if (n == 0) return ENOENT;
  if (s[0] == '/') return EXDEV;
  size_t end = n;
  while (s[end - 1] == '/') end--;
  size_t start = end;
  while (start > 0 && s[start - 1] != '/') start--;
  *p = (FsPath){s, n, start, end};
  return 0;
}

/* A last component no entry op may make, remove or rename: `.` or `..` (EINVAL). */
static int fs_dots(const FsPath *p) {
  size_t k = p->end - p->start;
  const char *c = p->s + p->start;
  return (k == 1 && c[0] == '.') || (k == 2 && c[0] == '.' && c[1] == '.');
}

#if !defined(__APPLE__)
/* openat2 of `path` beneath `dir`; the fd, or -1 with errno set. */
static int fs_beneath(int dir, const char *path, int64_t flags, uint64_t mode) {
  struct open_how how;
  memset(&how, 0, sizeof how);
  how.flags = (uint64_t)flags;
  how.mode = mode;
  how.resolve = RESOLVE_BENEATH;
  /* EAGAIN: the kernel gives up on a `..` while anything anywhere is renamed. It may also say so of
   * a file a lease holds, which stays so. */
  for (int again = 0;;) {
    long r = syscall(SYS_openat2, dir, path, &how, sizeof how);
    if (r >= 0) return (int)r;
    if (errno != EINTR && (errno != EAGAIN || again++ >= 1000)) return -1;
  }
}
#else
/* The links one walk follows before ELOOP: Linux's (and the interpreter's `MAX_LINKS`), not
 * Darwin's 32, so a path means the same on both. */
#define FS_MAX_LINKS 40
/* A walk's last step found a link it is to follow (`FsLast`). */
#define FS_LINK (-1)

/* A walk's last step on entry `name` of directory `pd`: 0 or the errno, or FS_LINK when `name`
 * is a link the walk is to follow. `dir` when a `/` (or `/.`) followed the name, which must then
 * be a directory and whose link is followed whatever the op. */
typedef int (*FsLast)(int pd, const char *name, int dir, void *ctx);

static int fs_is_link(int pd, const char *name) {
  struct stat st;
  return fstatat(pd, name, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISLNK(st.st_mode);
}

/* Whether component `c` (`k` bytes) is `.`. */
static int fs_is_dot(const char *c, size_t k) { return k == 1 && c[0] == '.'; }

/* `path` resolved beneath `dir` as `openat2(RESOLVE_BENEATH)` resolves it, its last step `last`'s:
 * `.` stays, `..` returns to the directory the walk came from and is EXDEV above `dir`, each link
 * met is read and its target walked from the link's directory (an absolute target EXDEV, an empty
 * one ENOENT, past FS_MAX_LINKS ELOOP), and a path that resolves to a directory itself (`.`,
 * `d/..`) ends at that directory's `.`. Every directory it passes is held open until the walk
 * ends, so `..` never looks a name up. 0 or the errno. */
static int fs_walk(int dir, const char *path, FsLast last, void *ctx) {
  size_t len = strlen(path), pos = 0, depth = 0, cap = 0;
  char *b = xrealloc(NULL, len + 1);
  memcpy(b, path, len + 1);
  int *held = NULL;
  int cur = dir, links = 0, err;
  char t[PATH_MAX];
  for (;;) {
    while (pos < len && b[pos] == '/') pos++;
    if (pos == len) {
      err = last(cur, ".", 1, ctx);
      break;
    }
    size_t e = pos;
    while (e < len && b[e] != '/') e++;
    if (fs_is_dot(b + pos, e - pos)) {
      pos = e;
      continue;
    }
    if (e - pos == 2 && b[pos] == '.' && b[pos + 1] == '.') {
      if (depth == 0) {
        err = EXDEV;
        break;
      }
      close(held[--depth]);
      cur = depth ? held[depth - 1] : dir;
      pos = e;
      continue;
    }
    /* Whether a component other than `.` follows this one. */
    int more = 0;
    for (size_t q = e; q < len && !more;) {
      while (q < len && b[q] == '/') q++;
      size_t r = q;
      while (r < len && b[r] != '/') r++;
      more = r > q && !fs_is_dot(b + q, r - q);
      q = r;
    }
    char c = b[e];
    b[e] = '\0';
    int r;
    if (more) {
      int fd;
      do fd = openat(cur, b + pos, O_SEARCH | O_NOFOLLOW | O_CLOEXEC);
      while (fd < 0 && errno == EINTR);
      if (fd >= 0) {
        if (depth == cap) {
          cap = cap ? 2 * cap : 8;
          held = xrealloc(held, cap * sizeof *held);
        }
        held[depth++] = cur = fd;
        b[e] = c;
        pos = e;
        continue;
      }
      r = errno;
      if ((r == ELOOP || r == ENOTDIR) && fs_is_link(cur, b + pos)) r = FS_LINK;
    } else {
      r = last(cur, b + pos, e < len, ctx);
    }
    if (r != FS_LINK) {
      err = r;
      break;
    }
    ssize_t n = readlinkat(cur, b + pos, t, sizeof t);
    b[e] = c;
    if (++links > FS_MAX_LINKS) {
      err = ELOOP;
      break;
    }
    if (n < 0) {
      /* No longer a link: the next round looks the name up again. */
      if (errno == EINVAL) continue;
      err = errno;
      break;
    }
    if ((size_t)n == sizeof t) {
      err = ENAMETOOLONG;
      break;
    }
    if (n == 0) {
      err = ENOENT;
      break;
    }
    if (t[0] == '/') {
      err = EXDEV;
      break;
    }
    size_t rest = len - e;
    char *nb = xrealloc(NULL, (size_t)n + rest + 1);
    memcpy(nb, t, (size_t)n);
    memcpy(nb + n, b + e, rest + 1);
    free(b);
    b = nb;
    len = (size_t)n + rest;
    pos = 0;
  }
  while (depth) close(held[--depth]);
  free(held);
  free(b);
  return err;
}

/* Whether `path` is names only: no `.` or `..` component and no trailing `/`, so a walk of it
 * meeting no link is one `openat` with `O_NOFOLLOW_ANY`. */
static int fs_plain(const char *path) {
  size_t len = strlen(path);
  if (len == 0 || path[len - 1] == '/') return 0;
  for (size_t pos = 0; pos < len;) {
    while (pos < len && path[pos] == '/') pos++;
    size_t e = pos;
    while (e < len && path[e] != '/') e++;
    if (fs_is_dot(path + pos, e - pos) || (e - pos == 2 && path[pos] == '.' && path[pos + 1] == '.'))
      return 0;
    pos = e;
  }
  return 1;
}

typedef struct {
  int64_t flags;
  uint64_t mode;
  int fd;
} FsOpenAt;

/* `fs_beneath`'s last step: the name opened with `O_NOFOLLOW`, a link followed unless the caller
 * asked for `O_NOFOLLOW` with no `/` after it. A `/` after the name asks for a directory: EISDIR
 * under `O_CREAT`, as Linux answers. */
static int fs_last_open(int pd, const char *name, int dir, void *ctx) {
  FsOpenAt *o = ctx;
  int fl = (int)o->flags;
  if (dir) {
    if (fl & O_CREAT) return EISDIR;
    fl |= O_DIRECTORY;
  }
  int fd;
  do fd = openat(pd, name, fl | O_NOFOLLOW, (mode_t)o->mode);
  while (fd < 0 && errno == EINTR);
  if (fd >= 0) {
    o->fd = fd;
    return 0;
  }
  int err = errno;
  if ((err == ELOOP || err == ENOTDIR) && (dir || !(o->flags & O_NOFOLLOW)) && fs_is_link(pd, name))
    return FS_LINK;
  return err;
}

/* `path` opened beneath `dir` as `openat2(RESOLVE_BENEATH)` opens it (`fs_walk`); the fd, or -1
 * with errno set. */
static int fs_beneath(int dir, const char *path, int64_t flags, uint64_t mode) {
#ifdef O_NOFOLLOW_ANY
  if (fs_plain(path)) {
    int fd;
    do fd = openat(dir, path, (int)flags | O_NOFOLLOW_ANY, (mode_t)mode);
    while (fd < 0 && errno == EINTR);
    /* A path longer than Darwin's PATH_MAX can still be walked one name at a time. */
    if (fd >= 0 || (errno != ELOOP && errno != ENOTDIR && errno != ENAMETOOLONG)) return fd;
  }
#endif
  FsOpenAt o = {flags, mode, -1};
  int err = fs_walk(dir, path, fs_last_open, &o);
  if (err) {
    errno = err;
    return -1;
  }
  return o.fd;
}
#endif

/* Whether `p` is one name, neither `.` nor `..`: no `/` in it, none after it. */
static int fs_one_name(const FsPath *p) {
  return p->start == 0 && p->end == p->n && !fs_dots(p);
}

/* OPENAT of one name (`fs_one_name`) beneath `dir`, as `fs_beneath` would open it, in one plain
 * `openat` unless the name is a link (decision 14135). Looked up from `dir`, a name that is no
 * link is an entry of `dir`, or the root of a file system mounted on one, which RESOLVE_BENEATH
 * also enters; `O_NOFOLLOW` fails on a link, a magic link too, before anything is opened,
 * created or truncated: ELOOP, or ENOTDIR under `O_DIRECTORY` (the kernel checks that first).
 * Those two are answered by `fs_beneath` on the same name, so a link means what it meant. */
static int fs_open_name(int dir, const char *name, int64_t flags, uint64_t mode) {
  int fd;
  do fd = openat(dir, name, (int)flags | O_NOFOLLOW, (mode_t)mode);
  while (fd < 0 && errno == EINTR);
  if (fd >= 0 || !(errno == ELOOP || (errno == ENOTDIR && (flags & O_DIRECTORY)))) return fd;
  return fs_beneath(dir, name, flags, mode);
}

/* The directory `p`'s last component is an entry of: `dir` itself when nothing leads to it,
 * else a fresh O_PATH descriptor the caller closes (`*owned`). 0 or the errno. */
static int fs_parent(int dir, FsPath *p, int *out, int *owned) {
  *owned = 0;
  if (p->start == 0) {
    *out = dir;
    return 0;
  }
#if !defined(__APPLE__)
  size_t at = p->start;
  int64_t flags = O_PATH | O_DIRECTORY | O_CLOEXEC;
#else
  /* Without its trailing `/`s, so a path of names takes `fs_beneath`'s one `openat`: O_SEARCH
   * asks for a directory, a link to one followed, as the `/` would. */
  size_t at = p->start;
  while (p->s[at - 1] == '/') at--;
  int64_t flags = O_SEARCH | O_CLOEXEC;
#endif
  char c = p->s[at];
  p->s[at] = '\0';
  int fd = fs_beneath(dir, p->s, flags, 0);
  int err = fd < 0 ? errno : 0;
  p->s[at] = c;
  if (err) return err;
  *out = fd;
  *owned = 1;
  return 0;
}

/* ---- MAP (R-Path clause 6, systems.md §11.14) ----
 * Linux only: Darwin has no file lease, so a MAP open there is EOPNOTSUPP, as the interpreter's
 * (`files::lease::take`), after the EISDIR of a directory.
 *
 * A MAP open's descriptor holds a snapshot of its file's bytes: the file mapped read-only, under
 * a read lease the descriptor takes first. While the lease is held no process opens the file for
 * writing or truncates it: one that tries makes the kernel signal the holder (MAP_SIGNAL, its
 * `si_fd` the descriptor; SIGIO, with none, when the signal cannot be queued) and wait, and
 * `map_break_slot` copies the mapping into private memory at the same address before it releases
 * the lease, so the bytes stay those of the open whatever the writer then does, and no read of
 * them faults. A copy that finds no memory, or that the room left below the process's memory
 * limits would not hold now or that cannot be read now (`map_room`, checked by the handler before
 * it copies), keeps the lease, so the writer waits for the close. The open refuses a file whose
 * copy, with the copies every live mapping still owes (`g_map_owed`), the process could not pay
 * for then, or whose room it cannot read (`map_affordable`). The residual is a writer the kernel
 * lets through once `fs.lease-break-time` (45 s by default) has passed with no release, which
 * takes a process that ran no handler, or held a mapping it could not copy, that long: a page the
 * writer truncated then reads zeros (`weir_dev_map_fault`) and the close answers EIO.
 *
 * A slot's `state` moves SETUP → LEASED → (COPYING → COPIED or HELD) → CLOSING under its owner and
 * the handlers: a break during SETUP makes it BROKEN, which fails the open with EAGAIN; a handler
 * touches a slot only from SETUP or LEASED, and the close waits out a COPYING one, so the copy
 * never reads an unmapped range and no stale signal releases a reused descriptor's lease. */
#if !defined(__APPLE__)
enum { MAP_SLOTS = WEIR_DEV_MAP_SLOTS };

/* A ThreadSanitizer build defers a signal until its thread leaves the interceptor it is in, so
 * a writer the program itself starts waits out `lease-break-time` on its own lease: no MAP there. */
#if defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define MAP_UNDER_TSAN 1
#endif
#endif
#ifndef MAP_UNDER_TSAN
#define MAP_UNDER_TSAN 0
#endif
enum {
  MAP_FREE,
  MAP_SETUP,
  MAP_LEASED,
  MAP_COPYING,
  MAP_COPIED,
  MAP_HELD, /* the copy found no memory: the lease stays until the close */
  MAP_BROKEN,
  MAP_CLOSING,
};

/* The page size, read at the first MAP open, so the signal handlers make no call for it. */
static size_t g_map_page;

typedef struct {
  int key;      /* the descriptor plus one; 0 for a free slot */
  int state;    /* MAP_* */
  int torn;     /* a SIGBUS gave a page of it zeros (`weir_dev_map_fault`) */
  uint8_t *base; /* the mapping, null for an empty file */
  size_t len;   /* the file's length at the open */
  size_t owed;  /* the span its copy would take, until the copy is made or the slot freed */
} MapSlot;

static MapSlot g_maps[MAP_SLOTS];
static const uint8_t g_map_none[1];
/* The slots in use: none, the common case, lets every close skip the slots (`map_close`). */
static int g_map_live;
/* The sum of the slots' `owed`: the copies the live mappings may yet have to make, which the
 * next open must leave room for (`map_affordable`). Added and taken modulo 2^64, so it is exact
 * once every slot has settled: wrapping it takes a span past any address space, whose `mmap`
 * fails and whose slot settles. */
static size_t g_map_owed;

/* Slot `s` owes no copy now: its `owed`, taken once whichever path gets there first, leaves the
 * sum. Async-signal-safe. */
static void map_settle(MapSlot *s) {
  size_t o = __atomic_exchange_n(&s->owed, 0, __ATOMIC_ACQ_REL);
  if (o) __atomic_sub_fetch(&g_map_owed, o, __ATOMIC_ACQ_REL);
}

/* What the handlers read the room with, one handler at a time (`g_map_room_lock`): a handler's
 * stack is no place for them, and `map_affordable`'s are the interrupted thread's. */
static char g_map_room_text[4096];
static char g_map_room_path[PATH_MAX];
static int g_map_room_lock;

static int map_room(uint64_t need, char *b, char *path);

/* What a copy of `need` bytes costs below a cgroup's limit: the bytes, its page tables (a 512th)
 * with a 512th to spare, and 8 MiB for the source pages the copy evicts from the inactive cache
 * before it has read them and faults back in. With the bytes alone, a cold-read mapping whose
 * copy just fit got the program OOM-killed (review MapReview3 P1-1). Saturating. */
static uint64_t map_margin(uint64_t need) {
  uint64_t m = need / 256 + ((uint64_t)8 << 20);
  return need > UINT64_MAX - m ? UINT64_MAX : need + m;
}

#define MAP_SIGNAL (SIGRTMIN + 4)

/* `len` rounded up to whole pages: what a mapping of `len` bytes spans. */
static size_t map_span(size_t len) {
  size_t page = __atomic_load_n(&g_map_page, __ATOMIC_RELAXED);
  return (len + page - 1) & ~(page - 1);
}

/* The slot of mapping descriptor `fd`, or null. Async-signal-safe. */
static MapSlot *map_slot_of(int64_t fd) {
  if (fd < 0 || fd >= INT_MAX || !__atomic_load_n(&g_map_live, __ATOMIC_ACQUIRE)) return NULL;
  for (int i = 0; i < MAP_SLOTS; i++) {
    if (__atomic_load_n(&g_maps[i].key, __ATOMIC_ACQUIRE) == (int)fd + 1) return &g_maps[i];
  }
  return NULL;
}

/* The copy that keeps a snapshot when a writer breaks the lease: private pages holding the
 * mapping's bytes, moved over it in one `mremap`, so a read beside it sees the bytes before or
 * after and never a hole. 0, or -1 when no memory was found. */
static int map_copy(MapSlot *s) {
  if (!s->base) return 0;
  size_t span = map_span(s->len);
  void *copy = mmap(NULL, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (copy == MAP_FAILED) return -1;
  memcpy(copy, s->base, s->len);
  if (mprotect(copy, span, PROT_READ) != 0 ||
      mremap(copy, span, span, MREMAP_MAYMOVE | MREMAP_FIXED, s->base) == MAP_FAILED) {
    munmap(copy, span);
    return -1;
  }
  return 0;
}

/* A writer waits on slot `s`'s lease, of descriptor `fd`. A slot still in SETUP is BROKEN (its
 * open fails) and its lease released; a LEASED one is copied, if the room left below the memory
 * limits holds the copy now, then its lease released, or else HELD, its lease kept: a copy past
 * a cgroup's `memory.max` would get the process killed, one past `memory.high` throttled past
 * `lease-break-time`. A room the handler cannot read (the open read it, so the descriptors ran
 * out since) holds the lease too: the writer waits for the close rather than risk the kill.
 * Copies are checked and made one at a time across threads, so two never count the same room.
 * The lease is released before the slot is COPIED, so a close, which waits out COPYING, never
 * frees the descriptor under the release. Any other state is left alone.
 * Async-signal-safe. */
static void map_break_slot(MapSlot *s, int fd) {
  int st = MAP_SETUP;
  if (__atomic_compare_exchange_n(&s->state, &st, MAP_BROKEN, 0, __ATOMIC_ACQ_REL,
                                  __ATOMIC_ACQUIRE)) {
    fcntl(fd, F_SETLEASE, F_UNLCK);
  } else if (st == MAP_LEASED && __atomic_compare_exchange_n(&s->state, &st, MAP_COPYING, 0,
                                                            __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
    /* Another thread's handler holds the lock for its copy: wait 1 ms at a time (`poll`, on
     * signal-safety(7)'s list, where `sched_yield` is not). */
    while (__atomic_exchange_n(&g_map_room_lock, 1, __ATOMIC_ACQUIRE)) poll(NULL, 0, 1);
    int copied = map_room(map_span(s->len), g_map_room_text, g_map_room_path) && map_copy(s) == 0;
    __atomic_store_n(&g_map_room_lock, 0, __ATOMIC_RELEASE);
    if (copied) {
      fcntl(fd, F_SETLEASE, F_UNLCK);
      map_settle(s);
      /* COPIED last: a close seeing it frees the slot and the descriptor, whose number a new MAP
       * open may then lease, and an `F_UNLCK` after that would release the new lease. */
      __atomic_store_n(&s->state, MAP_COPIED, __ATOMIC_RELEASE);
    } else {
      __atomic_store_n(&s->state, MAP_HELD, __ATOMIC_RELEASE);
    }
  }
}

/* MAP_SIGNAL: a writer waits on the lease of `si_fd`. */
static void map_break(int sig, siginfo_t *si, void *ctx) {
  (void)sig;
  (void)ctx;
  int saved = errno;
  MapSlot *s = map_slot_of(si->si_fd);
  if (s) map_break_slot(s, si->si_fd);
  errno = saved;
}

/* SIGIO: what the kernel sends instead of MAP_SIGNAL when that cannot be queued (the user's
 * RLIMIT_SIGPENDING reached), naming no descriptor, so every slot is broken. */
static void map_break_all(int sig) {
  (void)sig;
  int saved = errno;
  for (int i = 0; i < MAP_SLOTS; i++) {
    int key = __atomic_load_n(&g_maps[i].key, __ATOMIC_ACQUIRE);
    if (key) map_break_slot(&g_maps[i], key - 1);
  }
  errno = saved;
}

static pthread_once_t g_map_once = PTHREAD_ONCE_INIT;

/* Each break handler blocks the other while it runs, so no thread enters `g_map_room_lock` twice. */
static void map_signal_init(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = map_break;
  sa.sa_flags = SA_SIGINFO | SA_RESTART;
  sigemptyset(&sa.sa_mask);
  sigaddset(&sa.sa_mask, SIGIO);
  sigaction(MAP_SIGNAL, &sa, NULL);
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = map_break_all;
  sa.sa_flags = SA_RESTART;
  sigemptyset(&sa.sa_mask);
  sigaddset(&sa.sa_mask, MAP_SIGNAL);
  sigaction(SIGIO, &sa, NULL);
}

/* Whether `statfs`'s `f_type` names a file system MAP takes (WEIR_DEV_MAP_FS). */
static int map_local(int64_t type) {
#define MAP_FS_IS(t) || type == (t)
  return 0 WEIR_DEV_MAP_FS(MAP_FS_IS);
#undef MAP_FS_IS
}

/* The text of the small file `path` (a /proc or cgroup file) in `b`, NUL-terminated: 0, or the
 * errno of the `open` or `read` that failed. Async-signal-safe. */
static int map_text(const char *path, char *b, size_t cap) {
  int fd = open(path, O_RDONLY | O_CLOEXEC);
  if (fd < 0) return errno;
  ssize_t n = read(fd, b, cap - 1);
  int err = errno;
  close(fd);
  if (n < 0) return err;
  b[n] = '\0';
  return 0;
}

/* `a + b`, or UINT64_MAX past it. */
static uint64_t map_sat(uint64_t a, uint64_t b) {
  return a > UINT64_MAX - b ? UINT64_MAX : a + b;
}

/* The decimal number at `s` after spaces, saturating, or -1 where there is none (a cgroup's
 * `max`). Async-signal-safe. */
static int64_t map_num(const char *s) {
  while (*s == ' ' || *s == '\t') s++;
  if (*s < '0' || *s > '9') return -1;
  uint64_t v = 0;
  for (; *s >= '0' && *s <= '9'; s++) v = v > (UINT64_MAX - 9) / 10 ? UINT64_MAX : v * 10 + (uint64_t)(*s - '0');
  return v > INT64_MAX ? INT64_MAX : (int64_t)v;
}

/* Whether the text at `s` starts with `key`. Async-signal-safe. */
static int map_starts(const char *s, const char *key) {
  for (; *key; s++, key++)
    if (*s != *key) return 0;
  return 1;
}

/* The number after `key` at the start of a line of the text `b` (`/proc/meminfo`,
 * `/proc/self/status`, a cgroup's `memory.stat`), or -1. Async-signal-safe. */
static int64_t map_field(const char *b, const char *key) {
  while (*b) {
    if (map_starts(b, key)) {
      while (*key) key++, b++;
      return map_num(b);
    }
    while (*b && *b != '\n') b++;
    if (*b) b++;
  }
  return -1;
}

/* `path[at..]` replaced by `s`: the new end, or 0 when it does not fit. Async-signal-safe. */
static size_t map_put(char *path, size_t at, const char *s) {
  for (; *s; s++, at++) {
    if (at + 1 >= PATH_MAX) return 0;
    path[at] = *s;
  }
  path[at] = '\0';
  return at;
}

enum { MAP_NONE = -1, MAP_UNREAD = -2 };

/* The `memory.*` value `name` of the cgroup directory `path[..end]`: MAP_NONE for `max` or a
 * file the level does not have (no memory controller there), MAP_UNREAD for one that could not
 * be read (EMFILE at the descriptor limit). Async-signal-safe. */
static int64_t map_cgroup_value(char *path, size_t end, const char *name) {
  char v[64];
  if (!map_put(path, end, name)) return MAP_UNREAD;
  int err = map_text(path, v, sizeof v);
  if (err) return err == ENOENT ? MAP_NONE : MAP_UNREAD;
  return map_num(v);
}

/* Whether `need` bytes of anonymous memory fit now below the limits that would kill or stall the
 * process rather than fail an allocation: below `MemAvailable` under `vm.overcommit_memory` 0 or
 * 1, or `CommitLimit` less `Committed_AS` under 2, and below the lower of `memory.max` and
 * `memory.high` of each cgroup v2 above the process less its use: `memory.current` less
 * `memory.stat`'s `inactive_file`, the clean page cache the kernel reclaims before the copy's
 * faults kill or stall (a mapping's own pages once read among it). No when any of these cannot be
 * read: the descriptor limit reached, no /proc or no cgroup2 hierarchy mounted at
 * /sys/fs/cgroup, cgroup v1 or a hybrid one (`/proc/self/cgroup` not opening with its `0::`
 * line). Below a cgroup's limit `need` is charged with `map_margin`. `b` (4096 bytes) and `path`
 * (PATH_MAX) are scratch. Async-signal-safe. */
static int map_room(uint64_t need, char *b, char *path) {
  if (map_text("/proc/sys/vm/overcommit_memory", b, 4096) != 0) return 0;
  int strict = b[0] == '2';
  if (map_text("/proc/meminfo", b, 4096) != 0) return 0;
  if (strict) {
    int64_t limit = map_field(b, "CommitLimit:"), used = map_field(b, "Committed_AS:");
    if (limit < 0 || used < 0 || used > limit || (uint64_t)(limit - used) * 1024 < need) return 0;
  } else {
    int64_t avail = map_field(b, "MemAvailable:");
    if (avail < 0 || (uint64_t)avail * 1024 < need) return 0;
  }
  if (map_text("/proc/self/cgroup", b, 4096) != 0 || !map_starts(b, "0::")) return 0;
  const char *const root = "/sys/fs/cgroup";
  size_t top = map_put(path, 0, root), end = top;
  for (const char *c = b + 3; *c && *c != '\n'; c++) {
    if (end + 1 >= PATH_MAX) return 0;
    path[end++] = *c;
  }
  /* The hierarchy is there: every cgroup v2 directory has `cgroup.controllers`. */
  if (!map_put(path, end, "/cgroup.controllers") || map_text(path, b, 4096) != 0) return 0;
  while (end > top) {
    int64_t max = map_cgroup_value(path, end, "/memory.max");
    int64_t high = map_cgroup_value(path, end, "/memory.high");
    if (max == MAP_UNREAD || high == MAP_UNREAD) return 0;
    int64_t limit = max < 0 ? high : high < 0 ? max : (high < max ? high : max);
    if (limit >= 0) {
      int64_t cur = map_cgroup_value(path, end, "/memory.current");
      if (cur < 0 || !map_put(path, end, "/memory.stat") || map_text(path, b, 4096) != 0) return 0;
      int64_t inactive = map_field(b, "inactive_file ");
      if (inactive < 0) return 0;
      cur = cur > inactive ? cur - inactive : 0;
      if (cur > limit || (uint64_t)(limit - cur) < map_margin(need)) return 0;
    }
    while (end > top && path[end - 1] != '/') end--;
    if (end > top) end--;
  }
  return 1;
}

/* Whether the process can pay now for its copies when it maps `own` more bytes (a span), owing
 * `owed` in copies with them (this one's included): the copies fit `map_room`, and the address
 * space with this mapping and every owed copy fits `RLIMIT_AS` (one mapping alone needs
 * WEIR_DEV_MAP_AS_COPIES times its span). No when a limit's use cannot be read, so the handler,
 * which holds the lease then, meets an unreadable room only where the descriptors ran out since. */
static int map_affordable(uint64_t own, uint64_t owed) {
  static _Thread_local char b[4096];
  static _Thread_local char path[PATH_MAX];
  struct rlimit rl;
  if (getrlimit(RLIMIT_AS, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY) {
    if (map_text("/proc/self/status", b, sizeof b) != 0) return 0;
    int64_t vm = map_field(b, "VmSize:");
    if (vm < 0) return 0;
    uint64_t mapped = map_sat((uint64_t)vm * 1024, (WEIR_DEV_MAP_AS_COPIES - 1) * own);
    if (map_sat(mapped, owed) > rl.rlim_cur) return 0;
  }
  return map_room(owed, b, path);
}

/* Slot `s`, in SETUP, owes the copy of a mapping of `len` bytes from now: whether the process can
 * pay for it with every other copy owed (`map_affordable`). Added before it is judged, so two
 * opens at once each count the other's; taken back when the slot is freed. */
static int map_owe(MapSlot *s, size_t len) {
  size_t span = map_span(len);
  __atomic_store_n(&s->owed, span, __ATOMIC_RELEASE);
  return map_affordable(span, __atomic_add_fetch(&g_map_owed, span, __ATOMIC_ACQ_REL));
}

size_t weir_dev_map_owed(void) {
  return __atomic_load_n(&g_map_owed, __ATOMIC_ACQUIRE);
}

/* Frees slot `s`, unmapping what it maps. */
static void map_free(MapSlot *s) {
  map_settle(s);
  if (s->base) munmap(s->base, map_span(s->len));
  s->base = NULL;
  s->len = 0;
  s->torn = 0;
  __atomic_store_n(&s->state, MAP_FREE, __ATOMIC_RELAXED);
  __atomic_store_n(&s->key, 0, __ATOMIC_RELEASE);
  __atomic_sub_fetch(&g_map_live, 1, __ATOMIC_RELEASE);
}

/* Makes `fd`, just opened for reading, a mapping descriptor: EOPNOTSUPP for a file that is no
 * regular file or is on a file system off WEIR_DEV_MAP_FS (EISDIR for a directory), and in a
 * ThreadSanitizer build, which defers the lease's signal past the writer's wait; EMFILE when
 * MAP_SLOTS mappings are live; the lease's errno (EACCES for a file the process neither owns nor
 * may lease, EAGAIN for one open for writing); ENOMEM for a file whose copy, with those the live
 * mappings owe, the process could not pay for (`map_owe`); EAGAIN for a writer that broke the
 * lease before the mapping stood;
 * else the mapping's errno; 0 once the slot is LEASED. */
static int fs_map(int fd) {
  struct stat st;
  struct statfs sf;
  if (fstat(fd, &st) < 0) return errno;
  if (!g_map_page) __atomic_store_n(&g_map_page, (size_t)sysconf(_SC_PAGESIZE), __ATOMIC_RELAXED);
  if (S_ISDIR(st.st_mode)) return EISDIR;
  if (!S_ISREG(st.st_mode)) return EOPNOTSUPP;
  if (fstatfs(fd, &sf) < 0) return errno;
  if (!map_local((int64_t)sf.f_type)) return EOPNOTSUPP;
  if (MAP_UNDER_TSAN) return EOPNOTSUPP;
  MapSlot *s = NULL;
  for (int i = 0; i < MAP_SLOTS && !s; i++) {
    int free_key = 0;
    if (__atomic_compare_exchange_n(&g_maps[i].key, &free_key, fd + 1, 0, __ATOMIC_ACQ_REL,
                                    __ATOMIC_RELAXED)) {
      s = &g_maps[i];
    }
  }
  if (!s) return EMFILE;
  __atomic_add_fetch(&g_map_live, 1, __ATOMIC_ACQ_REL);
  __atomic_store_n(&s->state, MAP_SETUP, __ATOMIC_RELEASE);
  pthread_once(&g_map_once, map_signal_init);
  int err = 0;
  if (fcntl(fd, F_SETSIG, MAP_SIGNAL) < 0 || fcntl(fd, F_SETLEASE, F_RDLCK) < 0) {
    err = errno;
  } else if (fstat(fd, &st) < 0) {
    err = errno;
  } else if (!map_owe(s, (size_t)st.st_size)) {
    err = ENOMEM;
  } else if (st.st_size > 0) {
    void *b = mmap(NULL, (size_t)st.st_size, PROT_READ, MAP_SHARED, fd, 0);
    if (b == MAP_FAILED) err = errno;
    else s->base = b;
  }
  if (!err) {
    s->len = (size_t)st.st_size;
    int setup = MAP_SETUP;
    if (!__atomic_compare_exchange_n(&s->state, &setup, MAP_LEASED, 0, __ATOMIC_ACQ_REL,
                                     __ATOMIC_ACQUIRE)) {
      err = EAGAIN;
    }
  }
  if (err) map_free(s);
  return err;
}

/* A mapping descriptor's close, before the descriptor's: the mapping goes (its lease with the
 * descriptor), once no copy is running. EIO for a torn one, else 0; 0 for any other descriptor. */
static int map_close(int fd) {
  MapSlot *s = map_slot_of(fd);
  if (!s) return 0;
  for (;;) {
    int st = __atomic_load_n(&s->state, __ATOMIC_ACQUIRE);
    if (st == MAP_COPYING) {
      sched_yield();
      continue;
    }
    if (__atomic_compare_exchange_n(&s->state, &st, MAP_CLOSING, 0, __ATOMIC_ACQ_REL,
                                    __ATOMIC_ACQUIRE)) {
      break;
    }
  }
  int err = __atomic_load_n(&s->torn, __ATOMIC_ACQUIRE) ? EIO : 0;
  map_free(s);
  return err;
}

const uint8_t *weir_dev_map_bytes(int64_t fd, uint64_t *len) {
  MapSlot *s = map_slot_of(fd);
  *len = s && s->base ? (uint64_t)s->len : 0;
  return s && s->base ? s->base : g_map_none;
}

int weir_dev_map_fault(void *addr) {
  uint8_t *a = (uint8_t *)addr;
  if (!__atomic_load_n(&g_map_live, __ATOMIC_ACQUIRE)) return 0;
  for (int i = 0; i < MAP_SLOTS; i++) {
    MapSlot *s = &g_maps[i];
    if (!__atomic_load_n(&s->key, __ATOMIC_ACQUIRE) || !s->base) continue;
    size_t span = map_span(s->len);
    if (a < s->base || a >= s->base + span) continue;
    uint8_t *page = s->base + ((size_t)(a - s->base) & ~(map_span(1) - 1));
    size_t rest = (size_t)(s->base + span - page);
    if (mmap(page, rest, PROT_READ, MAP_FIXED | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) == MAP_FAILED)
      return 0;
    __atomic_store_n(&s->torn, 1, __ATOMIC_RELEASE);
    return 1;
  }
  return 0;
}
#else
static const uint8_t g_map_none[1];

static int fs_map(int fd) {
  struct stat st;
  if (fstat(fd, &st) < 0) return errno;
  return S_ISDIR(st.st_mode) ? EISDIR : EOPNOTSUPP;
}

static int map_close(int fd) {
  (void)fd;
  return 0;
}

size_t weir_dev_map_owed(void) { return 0; }

const uint8_t *weir_dev_map_bytes(int64_t fd, uint64_t *len) {
  (void)fd;
  *len = 0;
  return g_map_none;
}

int weir_dev_map_fault(void *addr) {
  (void)addr;
  return 0;
}
#endif

/* OPENAT, its flags and mode in their domain (`operand_err`). */
static int fs_open(int dir, char *s, size_t n, int64_t flags, int64_t mode, int64_t *val) {
  FsPath p;
  int err = fs_split(&p, s, n);
  if (err) return err;
  int64_t fl = O_CLOEXEC | O_NOCTTY;
  if (flags & WEIR_DEV_O_DIR) {
    fl |= O_DIRECTORY | O_RDONLY;
  } else {
    int rd = (flags & WEIR_DEV_O_READ) != 0, wr = (flags & WEIR_DEV_O_WRITE) != 0;
    fl |= rd && wr ? O_RDWR : wr ? O_WRONLY : O_RDONLY;
    if (flags & WEIR_DEV_O_CREATE) fl |= O_CREAT;
    if (flags & WEIR_DEV_O_TRUNC) fl |= O_TRUNC;
    if (flags & WEIR_DEV_O_EXCL) fl |= O_EXCL;
    if (flags & WEIR_DEV_O_APPEND) fl |= O_APPEND;
    /* A FIFO with no writer blocks an open; a regular file ignores O_NONBLOCK. */
    if (flags & WEIR_DEV_O_MAP) fl |= O_NONBLOCK;
  }
  if (flags & WEIR_DEV_O_NOFOLLOW) fl |= O_NOFOLLOW;
  uint64_t perm = (fl & O_CREAT) ? (uint64_t)mode : 0;
  int fd = fs_one_name(&p) ? fs_open_name(dir, s, fl, perm) : fs_beneath(dir, s, fl, perm);
  if (fd < 0) return errno;
  if (flags & WEIR_DEV_O_MAP) {
    err = fs_map(fd);
    if (err) {
      weir_dev_close(fd);
      return err;
    }
  }
  *val = fd;
  return 0;
}

/* MKDIRAT, with permissions `mode`, and REMOVEAT: a file is unlinked, and a directory (unlink's EISDIR) removed. */
static int fs_entry(int64_t op, int dir, char *s, size_t n, int64_t mode) {
  FsPath p;
  int err = fs_split(&p, s, n);
  if (err) return err;
  if (fs_dots(&p)) return EINVAL;
  int pd, owned;
  err = fs_parent(dir, &p, &pd, &owned);
  if (err) return err;
  const char *name = p.s + p.start;
  int r;
#if !defined(__APPLE__)
  if (op == WEIR_DEV_MKDIRAT) {
    r = mkdirat(pd, name, (mode_t)mode);
  } else {
    r = unlinkat(pd, name, 0);
    if (r < 0 && errno == EISDIR) r = unlinkat(pd, name, AT_REMOVEDIR);
  }
  err = r < 0 ? errno : 0;
#else
  /* The name without its trailing `/`s, which Darwin may follow as a link: Linux's answers kept by
   * hand. MKDIRAT makes a directory either way; REMOVEAT of `name/` is a directory's removal
   * (ENOTDIR for a link or a file, as Linux's unlink of `name/` answers), and of `name` an unlink
   * whose EPERM (Darwin's for a directory) or EISDIR tries the directory's, the first errno kept
   * when the entry is no directory. */
  int slash = p.end < p.n;
  p.s[p.end] = '\0';
  if (op == WEIR_DEV_MKDIRAT) {
    r = mkdirat(pd, name, (mode_t)mode);
    err = r < 0 ? errno : 0;
  } else if (slash) {
    r = unlinkat(pd, name, AT_REMOVEDIR);
    err = r < 0 ? errno : 0;
  } else {
    r = unlinkat(pd, name, 0);
    err = r < 0 ? errno : 0;
    if (err == EPERM || err == EISDIR) {
      r = unlinkat(pd, name, AT_REMOVEDIR);
      if (r == 0) err = 0;
      else if (errno != ENOTDIR) err = errno;
    }
  }
#endif
  if (owned) close(pd);
  return err;
}

/* renameat of `how` (WEIR_DEV_RENAME_*); 0 or the errno. */
static int fs_renameat(int fd, const char *from, int tdir, const char *to, int64_t how) {
  int r;
#if defined(__APPLE__)
  if (how) r = renameatx_np(fd, from, tdir, to, how == WEIR_DEV_RENAME_EXCHANGE ? RENAME_SWAP : RENAME_EXCL);
#else
  if (how) r = renameat2(fd, from, tdir, to, how == WEIR_DEV_RENAME_EXCHANGE ? RENAME_EXCHANGE : RENAME_NOREPLACE);
#endif
  else r = renameat(fd, from, tdir, to);
  return r < 0 ? errno : 0;
}

#if defined(__APPLE__)
/* 0 where entry `name` of `dir` is a directory, ENOTDIR where it is another node, a link not
 * followed; else the errno of finding out. */
static int fs_must_be_dir(int dir, const char *name) {
  struct stat st;
  if (fstatat(dir, name, &st, AT_SYMLINK_NOFOLLOW) < 0) return errno;
  return S_ISDIR(st.st_mode) ? 0 : ENOTDIR;
}
#endif

static int fs_rename(int dir, char *from, size_t nf, char *to, size_t nt, int64_t how) {
  FsPath f, t;
  int err = fs_split(&f, from, nf);
  if (!err) err = fs_split(&t, to, nt);
  if (err) return err;
  if (fs_dots(&f) || fs_dots(&t)) return EINVAL;
  int fd, tdir, fown, town;
  err = fs_parent(dir, &f, &fd, &fown);
  if (err) return err;
  err = fs_parent(dir, &t, &tdir, &town);
#if defined(__APPLE__)
  /* Both names without their trailing `/`s, which Darwin may follow as a link. Linux's answer to
   * one: ENOTDIR unless the entry renamed is a directory (a link is not followed), of an exchange
   * unless each entry its slash follows is, and of a name to be taken freshly EEXIST before that. */
  int fslash = f.end < f.n, tslash = t.end < t.n;
  t.s[t.end] = '\0';
  f.s[f.end] = '\0';
  if (!err && how == WEIR_DEV_RENAME_EXCHANGE) {
    if (tslash) err = fs_must_be_dir(tdir, t.s + t.start);
    if (!err && fslash) err = fs_must_be_dir(fd, f.s + f.start);
  } else if (!err && (fslash || tslash)) {
    int found = fs_must_be_dir(fd, f.s + f.start), held = fs_must_be_dir(tdir, t.s + t.start);
    int taken = how && (held == 0 || held == ENOTDIR);
    err = found == ENOTDIR && taken ? EEXIST : found;
  }
#endif
  if (!err) err = fs_renameat(fd, f.s + f.start, tdir, t.s + t.start, how);
  if (town) close(tdir);
  if (fown) close(fd);
  return err;
}

/* LINKAT: `to` names the file or link `from` does. A slash after `from` follows a last link, which
 * is held beneath `dir` as any is: the directory it leads to, which no name can be given to, is
 * opened there and stands in its place. */
static int fs_link(int dir, char *from, size_t nf, char *to, size_t nt) {
  FsPath f, t;
  int err = fs_split(&f, from, nf);
  if (!err) err = fs_split(&t, to, nt);
  if (err) return err;
  if (fs_dots(&f) || fs_dots(&t)) return EINVAL;
  int fd, tdir, fown, town, slash = f.end < f.n;
  if (slash) {
#if defined(__APPLE__)
    fd = fs_beneath(dir, f.s, O_SEARCH | O_CLOEXEC, 0);
#else
    fd = fs_beneath(dir, f.s, O_PATH | O_DIRECTORY | O_CLOEXEC, 0);
#endif
    err = fd < 0 ? errno : 0;
    fown = 1;
  } else {
    err = fs_parent(dir, &f, &fd, &fown);
  }
  if (err) return err;
  err = fs_parent(dir, &t, &tdir, &town);
  if (err) {
    /* A name that is not there is told before a second path that leads nowhere. */
    struct stat st;
    if (!slash && fstatat(fd, f.s + f.start, &st, AT_SYMLINK_NOFOLLOW) < 0) err = errno;
    if (fown) close(fd);
    return err;
  }
#if defined(__APPLE__)
  /* As `fs_symlink`'s: nothing is made at `name/`. */
  if (t.end < t.n) {
    t.s[t.end] = '\0';
    err = fs_must_be_dir(tdir, t.s + t.start);
    err = err == 0 || err == ENOTDIR ? EEXIST : err;
  } else
#endif
  if (linkat(fd, slash ? "." : f.s + f.start, tdir, t.s + t.start, 0) < 0) err = errno;
#if defined(__APPLE__)
  if (slash && err == EISDIR) err = EPERM;
#else
  /* Landlock refuses a link between two directories by EXDEV before the file system says EPERM. */
  struct stat a, b;
  if (slash && err == EXDEV && fstat(fd, &a) == 0 && fstat(tdir, &b) == 0 && a.st_dev == b.st_dev) err = EPERM;
#endif
  if (town) close(tdir);
  if (fown) close(fd);
  return err;
}

/* `len` bytes of blocks for `fd`'s file, its length as it was. */
static int fs_reserve(int fd, int64_t len) {
#if defined(__APPLE__)
  struct stat st;
  if (fstat(fd, &st) < 0) return errno;
  int64_t have = (int64_t)st.st_blocks * 512;
  if (len <= have) return 0;
  fstore_t s = {.fst_flags = F_ALLOCATEALL, .fst_posmode = F_PEOFPOSMODE, .fst_length = len - have};
  return fcntl(fd, F_PREALLOCATE, &s) < 0 ? errno : 0;
#else
  int r;
  do r = fallocate(fd, FALLOC_FL_KEEP_SIZE, 0, len);
  while (r < 0 && errno == EINTR);
  return r < 0 ? errno : 0;
#endif
}

/* SET_SIZE: with `reserve` the blocks are taken before the length changes, so that a full disk
 * refuses it whole. What fallocate says of a descriptor whose length cannot be set is ftruncate's
 * EINVAL. */
static int fs_set_size(int fd, int64_t len, int64_t reserve) {
  int err = reserve && len ? fs_reserve(fd, len) : 0;
  if (err == EBADF || err == EISDIR || err == ESPIPE || err == ENODEV) return EINVAL;
  if (err) return err;
  int r;
  do r = ftruncate(fd, len);
  while (r < 0 && errno == EINTR);
  return r < 0 ? errno : 0;
}

/* LOCK: the open file's own, so two descriptors of one process are held apart as two processes
 * are. It never waits. */
static int fs_lock(int fd, int64_t how) {
  struct stat st;
  if (fstat(fd, &st) < 0) return errno;
  if (S_ISDIR(st.st_mode)) return EISDIR;
  if (S_ISSOCK(st.st_mode)) return EINVAL;
  int what = how == WEIR_DEV_LOCK_NONE     ? LOCK_UN
             : how == WEIR_DEV_LOCK_SHARED ? LOCK_SH | LOCK_NB
                                           : LOCK_EX | LOCK_NB;
  return flock(fd, what) < 0 ? errno : 0;
}

/* SIZE: a directory is EISDIR, a socket ESPIPE, as the interpreter's `op_size`. */
static int fs_size(int fd, int64_t *val) {
  struct stat st;
  if (fstat(fd, &st) < 0) return errno;
  if (S_ISDIR(st.st_mode)) return EISDIR;
  if (S_ISSOCK(st.st_mode)) return ESPIPE;
  *val = (int64_t)st.st_size;
  return 0;
}

static int fs_name_cmp(const void *a, const void *b) {
  return strcmp(*(const char *const *)a, *(const char *const *)b);
}

int weir_dev_list_kind(int dir, const char *name, unsigned char d_type) {
  if (d_type != DT_UNKNOWN) return d_type;
  struct stat st;
  if (fstatat(dir, name, &st, AT_SYMLINK_NOFOLLOW) < 0) return errno == ENOENT ? 0 : -errno;
  return (int)((st.st_mode & S_IFMT) >> 12);
}

/* LIST's locks, one per descriptor number modulo LIST_LOCKS: a listing rewinds its descriptor and
 * reads it to the end, so two at once on one open directory would split its entries between
 * them. Each descriptor a program holds is an open directory of its own (PREOPEN opens the
 * directory again rather than `dup` it), so its number names it while it is open. */
#define LIST_LOCKS 64
static pthread_mutex_t g_list_locks[LIST_LOCKS] = {[0 ... LIST_LOCKS - 1] =
                                                       PTHREAD_MUTEX_INITIALIZER};

#if !defined(__APPLE__)
/* getdents64's record (`linux_dirent64`), each 8-byte aligned in the buffer: its kind byte just
 * before its name, so a record holds an entry as LIST writes it (kind, name, NUL). */
typedef struct {
  uint64_t ino;
  int64_t off;
  unsigned short reclen;
  unsigned char type;
  char name[];
} FsDirent;
_Static_assert(offsetof(FsDirent, name) == 19, "linux_dirent64's layout");

/* The buffer a listing is read into: doubled while less than a page of it is left, so one
 * getdents64 call takes a directory of a few hundred names. */
#define LIST_CHUNK 32768

#endif

/* std/fs.weir `whole` retries with less than one kind byte and Darwin's d_name left. */
#define LIST_ENTRY_MAX 1025
#if defined(__APPLE__)
_Static_assert(sizeof(((struct dirent *)0)->d_name) + 1 <= LIST_ENTRY_MAX, "directory record size");
#endif

/* A directory read and sorted (`fs_snapshot`): its getdents64 records (on Darwin, its entries as
 * LIST writes them), and the names in bytewise order, each just after its kind byte. */
typedef struct {
  char *ents;
  char **names;
  size_t nn;
} FsSnapshot;

/* The snapshot a LIST answered only in part, kept under its descriptor's lock for the call that
 * comes for the rest, with a larger buffer or from a later `at`: so a directory of `n` names that
 * passes the caller's buffer is read and sorted once, not once a doubling. It answers only the
 * descriptor it was read through, at the close generation it was read at (`fdgen_at`: every
 * close bumps it, so a number closed and opened again is a new directory), and while the program
 * has changed no entry anywhere since (`g_list_changes`), so every change the program makes is in
 * the next listing, as the interpreter's; another process's change between the two calls is one
 * the first call's read could as well have preceded. */
typedef struct {
  FsSnapshot snap;
  int fd;
  uint32_t gen;
  uint64_t changes;
} FsKept;
static FsKept g_list_kept[LIST_LOCKS];

/* Bumped by every op that may make, remove or rename an entry (`fs_run`): OPENAT with CREATE,
 * MKDIRAT, REMOVEAT, RENAMEAT, SYMLINKAT, LINKAT. */
static uint64_t g_list_changes;

static void fs_snapshot_free(FsSnapshot *s) {
  free(s->names);
  free(s->ents);
  *s = (FsSnapshot){0};
}

#if !defined(__APPLE__)
/* Directory `fd` from its first entry to its end, as getdents64's records: `*out` (the caller
 * frees it, an error or not), `*len` bytes. 0 or the errno; a descriptor that is not a
 * directory ENOTDIR (getdents64's, after the rewind a socket refuses). The caller holds the
 * descriptor's list lock. */
static int fs_dirents(int fd, char **out, size_t *len) {
  size_t cap = LIST_CHUNK, used = 0;
  char *b = xrealloc(NULL, cap);
  int err = 0;
  if (lseek(fd, 0, SEEK_SET) < 0 && errno != ESPIPE) err = errno;
  while (!err) {
    if (cap - used < 4096) {
      cap *= 2;
      b = xrealloc(b, cap);
    }
    long r = syscall(SYS_getdents64, fd, b + used, cap - used);
    if (r > 0) used += (size_t)r;
    else if (r == 0) break;
    else if (errno != EINTR) err = errno;
  }
  *out = b;
  *len = used;
  return err;
}

/* The whole directory read through `fd` from its start (`fs_dirents`), `.` and `..` left out,
 * each entry's kind written over its `d_type` byte (`weir_dev_list_kind`), sorted bytewise into
 * `s`; 0 or the errno, `s` freed on an error. An entry removed between the read and its
 * `fstatat` is left out, as one removed before the read would be. */
static int fs_snapshot(int fd, FsSnapshot *s) {
  size_t len;
  *s = (FsSnapshot){0};
  int err = fs_dirents(fd, &s->ents, &len);
  size_t cn = 0;
  for (size_t i = 0; !err && i < len;) {
    FsDirent *de = (FsDirent *)(s->ents + i);
    i += de->reclen;
    char *nm = de->name;
    if (nm[0] == '.' && (nm[1] == '\0' || (nm[1] == '.' && nm[2] == '\0'))) continue;
    int kind = weir_dev_list_kind(fd, nm, de->type);
    if (kind == 0) continue;
    if (kind < 0) {
      err = -kind;
      break;
    }
    de->type = (unsigned char)kind;
    if (s->nn == cn) {
      cn = cn ? 2 * cn : 64;
      s->names = xrealloc(s->names, cn * sizeof *s->names);
    }
    s->names[s->nn++] = nm;
  }
  if (err) fs_snapshot_free(s);
  else if (s->nn > 1) qsort(s->names, s->nn, sizeof *s->names, fs_name_cmp);
  return err;
}
#else
/* The whole directory read through `fd` from its start, `.` and `..` left out, sorted bytewise
 * into `s` as LIST writes each entry (kind byte, name, NUL; `weir_dev_list_kind`); 0 or the
 * errno, `s` freed on an error. Read by `readdir` through a duplicate of `fd`, which shares its
 * offset: rewound first, ENOTDIR for a descriptor that is no directory (fdopendir's). An entry
 * removed between the read and its `fstatat` is left out. */
static int fs_snapshot(int fd, FsSnapshot *s) {
  *s = (FsSnapshot){0};
  if (lseek(fd, 0, SEEK_SET) < 0 && errno != ESPIPE) return errno;
  int d = fcntl(fd, F_DUPFD_CLOEXEC, 0);
  if (d < 0) return errno;
  DIR *dp = fdopendir(d);
  if (!dp) {
    int err = errno;
    close(d);
    return err;
  }
  size_t cap = 4096, used = 0, cn = 0;
  char *b = xrealloc(NULL, cap);
  int err = 0;
  for (;;) {
    errno = 0;
    struct dirent *de = readdir(dp);
    if (!de) {
      err = errno;
      break;
    }
    const char *nm = de->d_name;
    if (nm[0] == '.' && (nm[1] == '\0' || (nm[1] == '.' && nm[2] == '\0'))) continue;
    int kind = weir_dev_list_kind(fd, nm, de->d_type);
    if (kind == 0) continue;
    if (kind < 0) {
      err = -kind;
      break;
    }
    size_t k = strlen(nm);
    while (cap - used < k + 2) {
      cap *= 2;
      b = xrealloc(b, cap);
    }
    if (s->nn == cn) {
      cn = cn ? 2 * cn : 64;
      s->names = xrealloc(s->names, cn * sizeof *s->names);
    }
    /* Its offset until the buffer stops moving. */
    s->names[s->nn++] = (char *)(uintptr_t)(used + 1);
    b[used] = (char)kind;
    memcpy(b + used + 1, nm, k + 1);
    used += k + 2;
  }
  closedir(dp);
  s->ents = b;
  for (size_t i = 0; i < s->nn; i++) s->names[i] = b + (uintptr_t)s->names[i];
  if (err) fs_snapshot_free(s);
  else if (s->nn > 1) qsort(s->names, s->nn, sizeof *s->names, fs_name_cmp);
  return err;
}
#endif

/* LIST: the entries of directory `fd` (`fs_snapshot`) from the `at`th, as many whole entries as
 * fit in `buf`, each its kind byte, its name and a NUL (systems.md §27.4); ERANGE when the first
 * does not. A call that leaves the caller unable to tell the listing whole (entries left, or less
 * than LIST_ENTRY_MAX of `buf` left) keeps its snapshot for the next call on `fd` (`FsKept`),
 * which answers from it rather than reading the directory again. */
static int fs_list(int fd, uint8_t *buf, uint64_t cap, uint64_t at, int64_t *val) {
  unsigned slot = (unsigned)fd % LIST_LOCKS;
  FsKept *kept = &g_list_kept[slot];
  uint32_t gen = weir_dev_closes(fd);
  uint64_t changes = __atomic_load_n(&g_list_changes, __ATOMIC_ACQUIRE);
  pthread_mutex_lock(&g_list_locks[slot]);
  FsSnapshot s;
  int err = 0;
  if (kept->snap.ents && kept->fd == fd && kept->gen == gen && kept->changes == changes) {
    s = kept->snap;
    kept->snap = (FsSnapshot){0};
  } else {
    fs_snapshot_free(&kept->snap);
    err = fs_snapshot(fd, &s);
  }
  if (!err) {
    uint64_t used = 0, count = 0;
    for (uint64_t i = at; i < s.nn; i++) {
      size_t k = strlen(s.names[i]) + 2;
      if (used + k > cap) break;
      memcpy(buf + used, s.names[i] - 1, k);
      used += k;
      count++;
    }
    if (count == 0 && at < s.nn) err = ERANGE;
    else *val = (int64_t)count;
    if (at + count < s.nn || cap - used < LIST_ENTRY_MAX) {
      *kept = (FsKept){s, fd, gen, changes};
      s = (FsSnapshot){0};
    }
    fs_snapshot_free(&s);
  }
  pthread_mutex_unlock(&g_list_locks[slot]);
  return err;
}

/* `fd`'s data brought to the device, as the interpreter's `sync_data`: fdatasync(2); on Darwin
 * `F_FULLFSYNC` (Rust's `sync_data` there; `fsync` leaves it in the drive's cache), whose
 * failure on a socket, a pipe or a character device is Linux's EINVAL. 0, or -1 with errno set. */
static int fs_datasync(int fd) {
#if !defined(__APPLE__)
  return fdatasync(fd);
#else
  if (fcntl(fd, F_FULLFSYNC) == 0) return 0;
  int err = errno;
  struct stat st;
  if (fstat(fd, &st) == 0 && (S_ISSOCK(st.st_mode) || S_ISFIFO(st.st_mode) || S_ISCHR(st.st_mode))) err = EINVAL;
  errno = err;
  return -1;
#endif
}

/* ---- children (systems.md §28.1) ----
 *
 * SPAWN answers a child descriptor: on Linux an epoll instance over the child's pidfd and this
 * side's ends of the pipes nobody took, so one readiness wait on it, by any backend, waits for
 * whatever comes next of the child. RECV of it (`child_next`) reads the pipes and asks for the
 * end; nothing reaps the child before CLOSE does, so its number and its group's name no other
 * process meanwhile. A cell of `g_child_of` says what a descriptor is: a child, or the end of a
 * pipe CHILD_PIPE handed out, which RECV and SEND read and write. */

/* What `weir_dev_child` answers. */
enum { CHILD_NONE, CHILD_PROCESS, CHILD_END };

#if defined(__linux__)
#ifndef CLONE_PIDFD
#define CLONE_PIDFD 0x1000
#endif
#ifndef CLOSE_RANGE_CLOEXEC
#define CLOSE_RANGE_CLOEXEC 4
#endif
/* `waitid`'s P_PIDFD, which <sys/wait.h> has since glibc 2.36. */
#define CHILD_P_PIDFD ((idtype_t)3)

typedef struct Child Child;
struct Child {
  pthread_mutex_t lock;
  int fd, pidfd;
  pid_t pid;
  int pipe[3];    /* this side's ends that nobody took; -1 */
  int group;      /* it leads a process group of its own */
  int ended;
  int status;     /* once ended: as its record has it */
  int left[3];    /* once ended: the bytes each output's pipe held then and still holds */
  int turn;       /* the output read first next, 1 or 2 */
  Child *next, **at;
};

/* A child whose close may not kill it (EPERM: it is another user's by now) and does not wait: each
 * later start and close reaps those that ended since, under `g_child_lock`. */
typedef struct ChildLeft ChildLeft;
struct ChildLeft {
  int pidfd;
  ChildLeft *next;
};

/* The cell of a pipe's end. */
static Child g_child_end;
/* The cell of a descriptor that finds programs. */
static Child g_search_path;
/* The cell of a program one found, open to be run alone. */
static Child g_search_program;
/* The cell of a signal descriptor. */
static Child g_signals;

enum { CHILD_CHUNK = 4096, CHILD_CHUNKS = 1 << 16 };
static Child **g_child_of[CHILD_CHUNKS];
/* The children not closed, under `g_child_lock`, as every change of a cell is. */
static Child *g_children;
static ChildLeft *g_children_left;
static pthread_mutex_t g_child_lock = PTHREAD_MUTEX_INITIALIZER;
/* Starts between their check of `g_child_halting` and their place in `g_children` (atomic). */
static int g_child_starts;
/* 1 once the process ends (atomic): no child is started any more. */
static int g_child_halting;
/* 1 once the process started one (atomic): until then no descriptor is looked up. */
static int g_child_any;
/* 1 in a confined program, whose filter refuses it a process. */
static int g_child_refused;

/* What the cell of `fd` holds. */
static Child *cell_at(int fd) {
  if (!__atomic_load_n(&g_child_any, __ATOMIC_ACQUIRE) || fd < 0) return NULL;
  uint32_t c = (uint32_t)fd / CHILD_CHUNK;
  Child **p = c < CHILD_CHUNKS ? __atomic_load_n(&g_child_of[c], __ATOMIC_ACQUIRE) : NULL;
  return p ? __atomic_load_n(&p[(uint32_t)fd % CHILD_CHUNK], __ATOMIC_ACQUIRE) : NULL;
}

static Child *child_at(int fd) {
  Child *c = cell_at(fd);
  return c == &g_search_path || c == &g_search_program ? NULL : c;
}

/* Whether `fd` is one of the two that find and name a program, whose every other op is EBADF: the kernel
 * refuses each by O_PATH but a stat. */
static int child_opaque(int fd) {
  const Child *c = cell_at(fd);
  return c == &g_search_path || c == &g_search_program;
}

int weir_dev_child(int fd) {
  const Child *c = child_at(fd);
  return !c ? CHILD_NONE : c == &g_child_end ? CHILD_END : CHILD_PROCESS;
}

/* Whether `c` is a cell of what is no process. */
static int child_marked(const Child *c) {
  return c == &g_child_end || c == &g_search_path || c == &g_search_program || c == &g_signals;
}

/* Under `g_child_lock`. */
static void child_set(int fd, Child *c) {
  uint32_t i = (uint32_t)fd / CHILD_CHUNK;
  if (i >= CHILD_CHUNKS) fatal("fd past the child table", 0);
  Child **p = g_child_of[i];
  if (!p) {
    p = xcalloc(CHILD_CHUNK, sizeof *p);
    __atomic_store_n(&g_child_of[i], p, __ATOMIC_RELEASE);
  }
  __atomic_store_n(&p[(uint32_t)fd % CHILD_CHUNK], c, __ATOMIC_RELEASE);
  __atomic_store_n(&g_child_any, 1, __ATOMIC_RELEASE);
}

/* SPAWN's record (rt_dev.h), its strings where they lie in it. */
typedef struct {
  char **argv, **envp;
  const uint8_t *input;
  size_t ninput;
} ChildSpec;

static uint32_t child_u32(const uint8_t *b) {
  return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

/* Reads the `n` bytes at `b` into `*s`, whose `argv` the caller frees: 0, or EINVAL. */
static int child_spec(uint8_t *b, size_t n, ChildSpec *s) {
  if (n < WEIR_DEV_SPEC_HEAD || (b[0] & ~WEIR_DEV_SPAWN_GROUP) || b[1] > WEIR_DEV_STREAM_BYTES ||
      b[2] > WEIR_DEV_STREAM_PIPE || (b[3] > WEIR_DEV_STREAM_PIPE && b[3] != WEIR_DEV_STREAM_OUTPUT))
    return EINVAL;
  size_t nargs = child_u32(b + 4), nvars = child_u32(b + 8), at = WEIR_DEV_SPEC_HEAD;
  /* Each string has its NUL at least. */
  if (nargs == 0 || nargs + nvars > n - at) return EINVAL;
  char **v = xcalloc(nargs + nvars + 2, sizeof *v);
  for (size_t i = 0; i < nargs + nvars; i++) {
    const uint8_t *end = memchr(b + at, 0, n - at);
    if (!end) {
      free(v);
      return EINVAL;
    }
    v[i < nargs ? i : i + 1] = (char *)b + at;
    at = (size_t)(end - b) + 1;
  }
  if (b[1] != WEIR_DEV_STREAM_BYTES && at != n) {
    free(v);
    return EINVAL;
  }
  *s = (ChildSpec){v, v + nargs + 1, b + at, n - at};
  return 0;
}

/* What the new process is told, in the memory it shares until it runs its program, and the errno
 * it leaves there. */
typedef struct {
  const ChildSpec *spec;
  int prog, cwd, streams[3]; /* a stream's descriptor; -1: this process's own */
  int group, script;
  int err;
} ChildStart;

/* ThreadSanitizer is in no process that shares its memory with another: there the new process has a copy
 * of it, but for the page `ChildStart` is in, and its code is not instrumented. */
#if defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define CHILD_COPIED 1
#endif
#endif
#ifndef CHILD_COPIED
#define CHILD_COPIED 0
#endif

/* `fd`, or a copy of it past the standard streams, which the new process is about to replace. */
__attribute__((no_sanitize("thread"))) static int child_above(int fd) {
  return fd < 0 || fd > 2 ? fd : (int)syscall(__NR_fcntl, fd, F_DUPFD_CLOEXEC, 3);
}

/* The new process while the thread that made it is held (CLONE_VFORK): system calls alone, with every
 * signal blocked. */
__attribute__((no_sanitize("thread"))) static int child_main(void *arg) {
  ChildStart *s = arg;
  /* The kernel's `struct sigaction` of a default action. An ignored signal would stay ignored in
   * the program, SIGPIPE above all. */
  static const uint64_t normal[8];
  const uint64_t none = 0;
  for (int sig = 1; sig <= 64; sig++) {
    if (sig != SIGKILL && sig != SIGSTOP) syscall(__NR_rt_sigaction, sig, normal, NULL, sizeof none);
  }
  int prog = child_above(s->prog), cwd = child_above(s->cwd), streams[3];
  int ok = prog >= 0 && cwd >= 0 && (!s->group || syscall(__NR_setpgid, 0, 0) == 0);
  for (int i = 0; ok && i < 3; i++) ok = (streams[i] = child_above(s->streams[i])) >= 0 || s->streams[i] < 0;
  for (int i = 0; ok && i < 3; i++) ok = streams[i] < 0 || syscall(__NR_dup3, streams[i], i, 0) >= 0;
  if (ok && syscall(__NR_fchdir, cwd) == 0) {
    if (syscall(__NR_close_range, 3u, ~0u, CLOSE_RANGE_CLOEXEC) < 0) {
      if (errno == EINVAL) errno = ENOSYS; /* before Linux 5.11 */
    } else if (!s->script || syscall(__NR_fcntl, prog, F_SETFD, 0) == 0) {
      syscall(__NR_rt_sigprocmask, SIG_SETMASK, &none, NULL, sizeof none);
      syscall(__NR_execveat, prog, "", s->spec->argv, s->spec->envp, AT_EMPTY_PATH);
    }
  }
  s->err = errno;
  for (;;) syscall(__NR_exit_group, 127);
}

#define CHILD_STACK 65536

/* How long a program that is open for writing is tried again, in milliseconds. A process between its
 * clone and its exec has the descriptors of every thread here, the one through which another thread
 * just wrote and closed a program among them. */
#define CHILD_BUSY_MS 200

/* The most a process that ends waits for each of the two, in milliseconds. */
#define CHILD_END_MS 500

/* Starts the process, which runs its program once this returns 0. */
static int child_clone(const ChildStart *start, Child *c) {
  /* What it is told at the start of its stack. */
  char *stack = mmap(NULL, CHILD_STACK, PROT_READ | PROT_WRITE,
                     (CHILD_COPIED ? MAP_SHARED : MAP_PRIVATE) | MAP_ANONYMOUS, -1, 0);
  if (stack == MAP_FAILED) return errno;
  ChildStart *s = (ChildStart *)(void *)stack;
  *s = *start;
  const uint64_t all = ~UINT64_C(0);
  uint64_t old;
  int err;
  for (int waited = 0;; waited += 2) {
    s->err = 0;
    syscall(__NR_rt_sigprocmask, SIG_SETMASK, &all, &old, sizeof all);
#if CHILD_COPIED
    c->pid = (pid_t)syscall(__NR_clone, CLONE_VFORK | CLONE_PIDFD | SIGCHLD, NULL, &c->pidfd, NULL, NULL);
    if (c->pid == 0) child_main(s);
#else
    c->pid = clone(child_main, stack + CHILD_STACK, CLONE_VM | CLONE_VFORK | CLONE_PIDFD | SIGCHLD, s, &c->pidfd);
#endif
    err = c->pid < 0 ? errno : s->err;
    syscall(__NR_rt_sigprocmask, SIG_SETMASK, &old, NULL, sizeof old);
    if (err && c->pid >= 0) {
      while (waitid(CHILD_P_PIDFD, (id_t)c->pidfd, NULL, WEXITED) < 0 && errno == EINTR) {}
      close(c->pidfd);
    }
    if (err) c->pidfd = -1;
    if (err != ETXTBSY || waited >= CHILD_BUSY_MS || __atomic_load_n(&g_child_halting, __ATOMIC_SEQ_CST)) break;
    nanosleep(&(struct timespec){0, 2000000}, NULL);
  }
  munmap(stack, CHILD_STACK);
  return err;
}

/* A file in memory that holds the `n` bytes at `b`, to be read from its start; -1 and errno. */
static int child_input(const uint8_t *b, size_t n) {
  int fd = memfd_create("input", MFD_CLOEXEC);
  if (fd < 0) return -1;
  size_t at = 0;
  while (at < n) {
    ssize_t w = pwrite(fd, b + at, n - at, (off_t)at);
    if (w > 0) {
      at += (size_t)w;
    } else if (w == 0 || errno != EINTR) {
      int err = w ? errno : EIO;
      close(fd);
      errno = err;
      return -1;
    }
  }
  return fd;
}

static int child_watch(const Child *c, int fd) {
  struct epoll_event e = {.events = EPOLLIN};
  return epoll_ctl(c->fd, EPOLL_CTL_ADD, fd, &e) < 0 ? errno : 0;
}

/* Sends `sig` to child `c` and to the group it leads, which the child itself may have left. A group's
 * leader that ended keeps the group's number until it is reaped, so nothing else is reached. 0, or the
 * errno of the child's own. */
static int child_signal(const Child *c, int sig) {
  int own = !c->group || getpgid(c->pid) != c->pid;
  if (c->group && kill(-c->pid, sig) < 0 && !own) return errno;
  return own && syscall(__NR_pidfd_send_signal, c->pidfd, sig, NULL, 0) < 0 ? errno : 0;
}

/* Reaps those of `g_children_left` that ended. Under `g_child_lock`. */
static void child_sweep(void) {
  for (ChildLeft **at = &g_children_left; *at;) {
    ChildLeft *l = *at;
    siginfo_t si = {0};
    if (waitid(CHILD_P_PIDFD, (id_t)l->pidfd, &si, WEXITED | WNOHANG) == 0 && si.si_pid == 0) {
      at = &l->next;
      continue;
    }
    *at = l->next;
    close(l->pidfd);
    free(l);
  }
}

/* Has the kernel forget child `c`, sent SIGKILL with the answer `err`: at once, or, where it may not be
 * killed, once it ended by itself. */
static void child_reap(Child *c, int err) {
  if (err != EPERM) {
    while (waitid(CHILD_P_PIDFD, (id_t)c->pidfd, NULL, WEXITED) < 0 && errno == EINTR) {}
    return;
  }
  ChildLeft *l = xcalloc(1, sizeof *l);
  l->pidfd = c->pidfd;
  c->pidfd = -1;
  pthread_mutex_lock(&g_child_lock);
  l->next = g_children_left;
  g_children_left = l;
  pthread_mutex_unlock(&g_child_lock);
}

static void child_free(Child *c) {
  for (int i = 0; i < 3; i++) {
    if (c->pipe[i] >= 0) close(c->pipe[i]);
  }
  if (c->pidfd >= 0) close(c->pidfd);
  pthread_mutex_destroy(&c->lock);
  free(c);
}

/* A process that has its children's ends ignored is told of none. */
static void child_heed(void) {
  struct sigaction a;
  if (sigaction(SIGCHLD, NULL, &a) == 0 && (a.sa_handler == SIG_IGN || (a.sa_flags & SA_NOCLDWAIT))) {
    memset(&a, 0, sizeof a);
    sigaction(SIGCHLD, &a, NULL);
  }
}

/* Whether program `fd` is a script, whose interpreter opens it by its number. One open to be run alone
 * is read through a descriptor of its own; where that may not be it is none, as no interpreter could. */
static int child_script(int fd) {
  char head[2], path[32];
  ssize_t n = pread(fd, head, 2, 0);
  if (n < 0 && errno == EBADF) {
    snprintf(path, sizeof path, "/proc/self/fd/%d", fd);
    int f = open(path, O_RDONLY | O_CLOEXEC);
    if (f < 0) return errno != EACCES;
    n = pread(f, head, 2, 0);
    close(f);
  }
  return n == 2 && head[0] == '#' && head[1] == '!';
}

static int child_spawn(int prog, int cwd, uint8_t *b, size_t n, int64_t *val) {
  ChildSpec spec;
  if (g_child_refused) return EPERM;
  int err = child_spec(b, n, &spec);
  if (err) return err;
  __atomic_add_fetch(&g_child_starts, 1, __ATOMIC_SEQ_CST);
  if (__atomic_load_n(&g_child_halting, __ATOMIC_SEQ_CST)) {
    __atomic_sub_fetch(&g_child_starts, 1, __ATOMIC_SEQ_CST);
    free(spec.argv);
    return EAGAIN;
  }
  child_heed();
  Child *c = xcalloc(1, sizeof *c);
  *c = (Child){.fd = -1, .pidfd = -1, .pipe = {-1, -1, -1}, .group = b[0] & WEIR_DEV_SPAWN_GROUP, .turn = 1};
  pthread_mutex_init(&c->lock, NULL);
  ChildStart s = {.spec = &spec, .prog = prog, .cwd = cwd, .streams = {-1, -1, -1}, .group = c->group};
  s.script = child_script(prog);
  c->fd = epoll_create1(EPOLL_CLOEXEC);
  if (c->fd < 0) err = errno;
  for (int i = 0; !err && i < 3; i++) {
    int p[2];
    switch (b[1 + i]) {
    case WEIR_DEV_STREAM_NULL:
      if ((s.streams[i] = open("/dev/null", (i ? O_WRONLY : O_RDONLY) | O_CLOEXEC)) < 0) err = errno;
      break;
    case WEIR_DEV_STREAM_BYTES:
      if ((s.streams[i] = child_input(spec.input, spec.ninput)) < 0) err = errno;
      break;
    case WEIR_DEV_STREAM_PIPE:
      if (pipe2(p, O_CLOEXEC) < 0) {
        err = errno;
        break;
      }
      c->pipe[i] = p[i ? 0 : 1];
      s.streams[i] = p[i ? 1 : 0];
      /* This side's end alone: the flag is the open file's, and each end is its own. */
      if (fcntl(c->pipe[i], F_SETFL, O_NONBLOCK) < 0) err = errno;
      if (!err && i) err = child_watch(c, c->pipe[i]);
      break;
    default:
      break;
    }
  }
  /* The descriptor of its output twice, or this process's own output. */
  if (b[3] == WEIR_DEV_STREAM_OUTPUT) s.streams[2] = s.streams[1] >= 0 ? s.streams[1] : 1;
  if (!err) err = child_clone(&s, c);
  for (int i = 0; i < 3; i++) {
    if (s.streams[i] >= 0 && b[1 + i] != WEIR_DEV_STREAM_OUTPUT) close(s.streams[i]);
  }
  free(spec.argv);
  if (!err && (err = child_watch(c, c->pidfd))) child_reap(c, child_signal(c, SIGKILL));
  if (err) {
    __atomic_sub_fetch(&g_child_starts, 1, __ATOMIC_SEQ_CST);
    if (c->fd >= 0) close(c->fd);
    child_free(c);
    return err;
  }
  pthread_mutex_lock(&g_child_lock);
  c->at = &g_children;
  c->next = g_children;
  if (c->next) c->next->at = &c->next;
  g_children = c;
  child_set(c->fd, c);
  child_sweep();
  pthread_mutex_unlock(&g_child_lock);
  __atomic_sub_fetch(&g_child_starts, 1, __ATOMIC_SEQ_CST);
  *val = c->fd;
  return 0;
}

/* Whether `c`, whose lock is held, ended, which this leaves the kernel to remember. As it is first
 * seen, what its pipes hold is all of its own output; a process it left behind may still write. */
static int child_ended(Child *c) {
  siginfo_t si = {0};
  if (c->ended) return 1;
  if (waitid(CHILD_P_PIDFD, (id_t)c->pidfd, &si, WEXITED | WNOHANG | WNOWAIT) < 0 || si.si_pid == 0) return 0;
  c->ended = 1;
  c->status = si.si_code == CLD_EXITED ? si.si_status & 255 : 256 + si.si_status + (si.si_code == CLD_DUMPED ? 128 : 0);
  for (int i = 1; i < 3; i++) {
    if (c->pipe[i] < 0 || ioctl(c->pipe[i], FIONREAD, &c->left[i]) < 0) c->left[i] = 0;
  }
  return 1;
}

/* RECV of child `c`: the next record of it in the `n` bytes at `b`, its length, or -EAGAIN. From
 * `until` on one that runs is late whatever it wrote: a child that writes on and on would never be. */
static int64_t child_next(Child *c, uint8_t *b, size_t n, int64_t until) {
  if (n < WEIR_DEV_CHILD_RECORD) return -EINVAL;
  pthread_mutex_lock(&c->lock);
  int64_t r = 0;
  if (until != INT64_MAX && until <= weir_dev_now() && !child_ended(c)) {
    pthread_mutex_unlock(&c->lock);
    return -ETIMEDOUT;
  }
  for (int again = 1; !r && again;) {
    for (int k = 0; !r && k < 2; k++) {
      int i = k ? 3 - c->turn : c->turn;
      size_t most = n - 1;
      if (c->ended && (size_t)c->left[i] < most) most = (size_t)c->left[i];
      while (c->pipe[i] >= 0) {
        ssize_t got = most ? read(c->pipe[i], b + 1, most) : 0;
        if (got < 0 && errno == EINTR) continue;
        if (got < 0 && errno == EAGAIN && !c->ended) break;
        if (got > 0) {
          if (c->ended) c->left[i] -= (int)got;
          c->turn = 3 - i;
          b[0] = (uint8_t)i;
          r = got + 1;
          break;
        }
        /* Its end; the epoll instance forgets a closed pipe by itself. */
        close(c->pipe[i]);
        c->pipe[i] = -1;
      }
    }
    if (r) break;
    if (c->ended) {
      b[0] = 0;
      weir_dev_put_le(b, 1, 2, (uint64_t)c->status);
      r = WEIR_DEV_CHILD_RECORD;
    } else {
      again = child_ended(c);
    }
  }
  pthread_mutex_unlock(&c->lock);
  return r ? r : -EAGAIN;
}

/* ---- signals (systems.md §28.3) ----
 *
 * SIGNALS answers a copy of a wake descriptor, which the handler makes readable once it has marked its
 * signal as come; a RECV of it takes the marks. The handler finds the wake descriptor by its signal, and
 * may still be at it on another thread while the signal descriptor is closed, so a wake descriptor is
 * never closed: it goes to the next SIGNALS, for which a late post is a wake for nothing. Which of the
 * two a signal has changes under `g_signal_lock`. */
typedef struct {
  int wake; /* its holder's wake descriptor + 1, 0 for none (atomic) */
  int fd;   /* its holder, the signal descriptor + 1, 0 for none (atomic) */
  struct sigaction was;
} Signal;

/* Those that ask a process to end: one its holder never told of is sent again as the holder closes. */
#define SIGNAL_ENDS (UINT32_C(1) << SIGINT | UINT32_C(1) << SIGTERM)

static Signal g_signal[WEIR_DEV_SIGNAL_LAST + 1];
/* Those that came and nobody read, a bit each (atomic), and those their holder told of (atomic). */
static uint32_t g_signal_came;
static uint32_t g_signal_told;
static pthread_mutex_t g_signal_lock = PTHREAD_MUTEX_INITIALIZER;
/* The wake descriptors no signal has, at most one for each signal. */
static int g_signal_spare[WEIR_DEV_SIGNAL_LAST];
static int g_signal_spares;

/* Sends `sig`, which came and has no holder any more, to what it does without one, where it asks for an
 * end nobody was told of. Either the handler or the close comes here first, and takes the mark. */
static void signal_passed_on(int sig) {
  uint32_t bit = UINT32_C(1) << sig;
  uint32_t came = __atomic_fetch_and(&g_signal_came, ~bit, __ATOMIC_SEQ_CST) & bit;
  if (came & SIGNAL_ENDS & ~__atomic_load_n(&g_signal_told, __ATOMIC_ACQUIRE)) kill(getpid(), sig);
}

static void signal_came(int sig) {
  int err = errno;
  __atomic_or_fetch(&g_signal_came, UINT32_C(1) << sig, __ATOMIC_SEQ_CST);
  /* The mark, then the holder; the close takes the holder away, then looks at the mark. */
  int wake = __atomic_load_n(&g_signal[sig].wake, __ATOMIC_SEQ_CST);
  if (wake) wake_post(wake - 1);
  else signal_passed_on(sig);
  errno = err;
}

/* The signals that `fd` has, a bit each. */
static uint32_t signals_of(int fd) {
  uint32_t set = 0;
  for (int sig = 1; sig <= WEIR_DEV_SIGNAL_LAST; sig++) {
    if (__atomic_load_n(&g_signal[sig].fd, __ATOMIC_ACQUIRE) == fd + 1) set |= UINT32_C(1) << sig;
  }
  return set;
}

/* SIGNALS. */
static int signals_open(int64_t set, int64_t *val) {
  if (!weir_dev_signal_set(set)) return EINVAL;
  int err = 0, wake = -1, fd = -1;
  pthread_mutex_lock(&g_signal_lock);
  for (int sig = 1; sig <= WEIR_DEV_SIGNAL_LAST; sig++) {
    if ((set >> sig & 1) && g_signal[sig].fd) err = EBUSY;
  }
  if (!err) {
    wake = g_signal_spares ? g_signal_spare[--g_signal_spares] : wake_make();
    if (wake < 0) err = -wake;
    else if ((fd = fcntl(wake, F_DUPFD_CLOEXEC, 0)) < 0) err = errno;
    if (err && wake >= 0) g_signal_spare[g_signal_spares++] = wake;
  }
  if (!err) {
    pthread_mutex_lock(&g_child_lock);
    child_set(fd, &g_signals);
    pthread_mutex_unlock(&g_child_lock);
    /* What came before the last holder's close is not this one's. */
    __atomic_and_fetch(&g_signal_came, ~(uint32_t)set, __ATOMIC_ACQ_REL);
    __atomic_and_fetch(&g_signal_told, ~(uint32_t)set, __ATOMIC_ACQ_REL);
    sigset_t open;
    sigemptyset(&open);
    for (int sig = 1; sig <= WEIR_DEV_SIGNAL_LAST; sig++) {
      if (!(set >> sig & 1)) continue;
      __atomic_store_n(&g_signal[sig].wake, wake + 1, __ATOMIC_RELEASE);
      __atomic_store_n(&g_signal[sig].fd, fd + 1, __ATOMIC_RELEASE);
      sigaddset(&open, sig);
      sigaction(sig, NULL, &g_signal[sig].was);
      if (g_signal[sig].was.sa_handler == SIG_IGN) continue;
      struct sigaction sa;
      memset(&sa, 0, sizeof sa);
      sa.sa_handler = signal_came;
      sa.sa_flags = SA_RESTART | SA_ONSTACK;
      sigemptyset(&sa.sa_mask);
      sigaction(sig, &sa, NULL);
    }
    /* A signal the process was started with held back would come to no thread. */
    pthread_sigmask(SIG_UNBLOCK, &open, NULL);
    *val = fd;
  }
  pthread_mutex_unlock(&g_signal_lock);
  return err;
}

/* RECV of signal descriptor `fd`: how many signals it wrote, or -EAGAIN. */
static int64_t signals_next(int fd, uint8_t *b, size_t n) {
  if (n == 0) return -EINVAL;
  uint32_t set = signals_of(fd);
  wake_drain(fd);
  uint32_t there = __atomic_fetch_and(&g_signal_came, ~set, __ATOMIC_ACQ_REL) & set, came = there;
  int64_t k = weir_dev_signal_take(&came, b, n);
  __atomic_or_fetch(&g_signal_told, there & ~came, __ATOMIC_ACQ_REL);
  if (came) {
    __atomic_or_fetch(&g_signal_came, came, __ATOMIC_ACQ_REL);
    wake_post(fd);
  }
  return k ? k : -EAGAIN;
}

/* Whether a RECV of signal descriptor `fd`, found ready to read, would be answered. A late post would
 * keep it ready for nothing. */
static int signals_ready(int fd) {
  uint32_t set = signals_of(fd);
  if (__atomic_load_n(&g_signal_came, __ATOMIC_ACQUIRE) & set) return 1;
  wake_drain(fd);
  if (!(__atomic_load_n(&g_signal_came, __ATOMIC_ACQUIRE) & set)) return 0;
  wake_post(fd);
  return 1;
}

/* KILL of signal descriptor `fd`: to this process, which may be ignoring it. */
static int signals_kill(int fd, int64_t sig) {
  if (sig < 1 || sig > WEIR_DEV_SIGNAL_LAST || !(signals_of(fd) >> sig & 1)) return EINVAL;
  return kill(getpid(), (int)sig) < 0 ? errno : 0;
}

/* Before the close of signal descriptor `fd`: each signal does again what it did. One still on its way,
 * by a KILL of the program's own say, does nothing, unless it asks for an end that was never told of:
 * that one is not to be lost. */
static void signals_close(int fd) {
  uint32_t set = signals_of(fd);
  int wake = -1;
  pthread_mutex_lock(&g_signal_lock);
  for (int sig = 1; sig <= WEIR_DEV_SIGNAL_LAST; sig++) {
    if (!(set >> sig & 1)) continue;
    uint32_t told = __atomic_load_n(&g_signal_told, __ATOMIC_ACQUIRE);
    /* What is pending goes as the signal is ignored. */
    if (!(SIGNAL_ENDS & ~told & UINT32_C(1) << sig)) signal(sig, SIG_IGN);
    sigaction(sig, &g_signal[sig].was, NULL);
    wake = g_signal[sig].wake - 1;
    __atomic_store_n(&g_signal[sig].wake, 0, __ATOMIC_SEQ_CST);
    __atomic_store_n(&g_signal[sig].fd, 0, __ATOMIC_RELEASE);
    signal_passed_on(sig);
  }
  if (wake >= 0) g_signal_spare[g_signal_spares++] = wake;
  pthread_mutex_unlock(&g_signal_lock);
}

int64_t weir_dev_child_io(const WeirDevOp *op) {
  int fd = (int)op->fd;
  Child *c = child_at(fd);
  if (!c || (c != &g_child_end && op->op != WEIR_DEV_RECV)) return -ENOTSOCK;
  if (c == &g_signals) return signals_next(fd, op->buf, (size_t)op->len);
  if (c != &g_child_end) return child_next(c, op->buf, (size_t)op->len, op->x);
  ssize_t n;
  do {
    n = op->op == WEIR_DEV_RECV ? read(fd, op->buf, (size_t)op->len) : write(fd, op->buf, (size_t)op->len);
  } while (n < 0 && errno == EINTR);
  return n < 0 ? -errno : n;
}

int weir_dev_child_ready(int fd) {
  Child *c = child_at(fd);
  if (!c || c == &g_child_end) return 1;
  if (c == &g_signals) return signals_ready(fd);
  pthread_mutex_lock(&c->lock);
  struct pollfd p[3] = {{c->pipe[1], POLLIN, 0}, {c->pipe[2], POLLIN, 0}, {c->pidfd, POLLIN, 0}};
  poll(p, 3, 0);
  int r = c->ended || ((p[0].revents | p[1].revents | p[2].revents) & POLLIN);
  /* A pipe at its end is no record, and would keep the instance ready. */
  for (int i = 0; i < 2; i++) {
    if (!(p[i].revents & POLLHUP) || (p[i].revents & POLLIN)) continue;
    close(c->pipe[i + 1]);
    c->pipe[i + 1] = -1;
  }
  pthread_mutex_unlock(&c->lock);
  return r;
}

static int child_pipe(int fd, int64_t stream, int64_t *val) {
  Child *c = child_at(fd);
  if (!c || child_marked(c) || stream < 0 || stream > 2) return EINVAL;
  pthread_mutex_lock(&c->lock);
  int p = c->pipe[stream];
  if (p >= 0) {
    if (stream) epoll_ctl(c->fd, EPOLL_CTL_DEL, p, NULL);
    c->pipe[stream] = -1;
  }
  pthread_mutex_unlock(&c->lock);
  if (p < 0) return EINVAL;
  pthread_mutex_lock(&g_child_lock);
  child_set(p, &g_child_end);
  pthread_mutex_unlock(&g_child_lock);
  *val = p;
  return 0;
}

/* PATH as the process started with it: what `setenv` puts in its place later is another string. */
static const char *g_path;
/* The directories it named, each open for its names alone, once one asked for them; under
 * `g_child_lock` until then. */
static int *g_search;
static size_t g_nsearch;
static int g_searched;

/* Whether `err` says that the system or the process is short of something, not what a file is. */
static int is_shortage(int err) { return err == EMFILE || err == ENFILE || err == ENOMEM; }

/* Opens the directories of `g_path`, under `g_child_lock`. An entry that is no absolute path is none: it
 * would be another directory wherever the program stands. One that cannot be opened is none either, nor
 * is a repeated one. Short of descriptors it leaves nothing open, for the next call to begin again. */
static int search_open(void) {
  for (const char *p = g_path; p;) {
    const char *end = strchrnul(p, ':');
    size_t n = (size_t)(end - p);
    char path[PATH_MAX];
    int again = 0;
    for (const char *q = g_path; q < p && !again; q = strchrnul(q, ':') + 1)
      again = (size_t)(strchrnul(q, ':') - q) == n && memcmp(q, p, n) == 0;
    if (*p == '/' && n < sizeof path && !again) {
      memcpy(path, p, n);
      path[n] = 0;
      int fd = open(path, O_PATH | O_DIRECTORY | O_CLOEXEC);
      if (fd >= 0) {
        g_search = xrealloc(g_search, (g_nsearch + 1) * sizeof *g_search);
        g_search[g_nsearch++] = fd;
      } else if (is_shortage(errno)) {
        int err = errno;
        while (g_nsearch > 0) close(g_search[--g_nsearch]);
        return err;
      }
    }
    p = *end ? end + 1 : NULL;
  }
  g_searched = 1;
  return 0;
}

/* SEARCH_PATH. */
static int search_path(int64_t *val) {
  if (g_child_refused) return EPERM;
  pthread_mutex_lock(&g_child_lock);
  int err = g_searched ? 0 : search_open();
  if (!err) {
    /* A descriptor that can do nothing: no read or write of it waits, and no name is beneath it. */
    int fd = open("/dev/null", O_PATH | O_CLOEXEC);
    if (fd < 0) err = errno;
    else child_set(fd, &g_search_path);
    *val = fd;
  }
  pthread_mutex_unlock(&g_child_lock);
  return err;
}

/* FIND_PROGRAM: `name` in the first of those directories that has a file of that name this process may
 * run, by whatever links the system follows. The descriptor (O_PATH) reads nothing. */
static int find_program(int fd, const char *name, size_t n, int64_t *val) {
  char s[NAME_MAX + 1];
  if (g_child_refused) return EPERM;
  if (cell_at(fd) != &g_search_path || n == 0 || memchr(name, '/', n) || memchr(name, 0, n) ||
      (name[0] == '.' && (n == 1 || (n == 2 && name[1] == '.'))))
    return EINVAL;
  if (n > NAME_MAX) return ENOENT;
  memcpy(s, name, n);
  s[n] = 0;
  int err = ENOENT;
  for (size_t i = 0; i < g_nsearch; i++) {
    int f = openat(g_search[i], s, O_PATH | O_CLOEXEC);
    struct stat st;
    if (f < 0 && is_shortage(errno)) return errno;
    if (f < 0) continue;
    if (fstat(f, &st) == 0 && S_ISREG(st.st_mode) &&
        syscall(__NR_faccessat2, f, "", X_OK, AT_EACCESS | AT_EMPTY_PATH) == 0) {
      pthread_mutex_lock(&g_child_lock);
      child_set(f, &g_search_program);
      pthread_mutex_unlock(&g_child_lock);
      *val = f;
      return 0;
    }
    close(f);
    err = EACCES;
  }
  return err;
}

static int child_kill(int fd, int64_t sig) {
  Child *c = child_at(fd);
  if (c == &g_signals) return signals_kill(fd, sig);
  if (!c || c == &g_child_end || sig < 1 || sig > 64) return EINVAL;
  pthread_mutex_lock(&c->lock);
  int r = child_ended(c) ? ESRCH : child_signal(c, (int)sig);
  pthread_mutex_unlock(&c->lock);
  return r;
}

/* Before the close of `fd`: a child is ended, and `fd` no longer one. */
static void child_close(int fd) {
  Child *c = cell_at(fd);
  if (!c) return;
  if (c == &g_signals) signals_close(fd);
  int err = 0;
  pthread_mutex_lock(&g_child_lock);
  child_set(fd, NULL);
  int marked = child_marked(c);
  if (!marked) {
    /* Killed while a halt still finds it. */
    err = child_signal(c, SIGKILL);
    *c->at = c->next;
    if (c->next) c->next->at = c->at;
  }
  child_sweep();
  pthread_mutex_unlock(&g_child_lock);
  if (marked) return;
  child_reap(c, err);
  child_free(c);
}

void weir_dev_children_end(void) {
  __atomic_store_n(&g_child_halting, 1, __ATOMIC_SEQ_CST);
  /* What has begun to start comes to the list or to nothing, and a thread has the lock for a moment. A
   * fault's handler may stand on the one that does either: no wait here is for ever. */
  int waited = 0, held = 0;
  const struct timespec ms = {0, 1000000};
  for (; __atomic_load_n(&g_child_starts, __ATOMIC_SEQ_CST) && waited < CHILD_END_MS; waited++) nanosleep(&ms, NULL);
  if (!__atomic_load_n(&g_child_any, __ATOMIC_ACQUIRE)) return;
  for (; !(held = pthread_mutex_trylock(&g_child_lock) == 0) && waited < 2 * CHILD_END_MS; waited++) nanosleep(&ms, NULL);
  if (!held) return;
  for (const Child *c = g_children; c; c = c->next) child_signal(c, SIGKILL);
  pthread_mutex_unlock(&g_child_lock);
}
#else
/* macOS starts no child: what it would take is docs/systems.md §28.1's. */
int weir_dev_child(int fd) {
  (void)fd;
  return CHILD_NONE;
}
static int child_spawn(int prog, int cwd, uint8_t *b, size_t n, int64_t *val) {
  (void)prog, (void)cwd, (void)b, (void)n, (void)val;
  return ENOSYS;
}
int64_t weir_dev_child_io(const WeirDevOp *op) {
  (void)op;
  return -ENOTSOCK;
}
int weir_dev_child_ready(int fd) {
  (void)fd;
  return 1;
}
static int child_pipe(int fd, int64_t stream, int64_t *val) {
  (void)fd, (void)stream, (void)val;
  return EINVAL;
}
static int child_kill(int fd, int64_t sig) {
  (void)fd, (void)sig;
  return EINVAL;
}
static void child_close(int fd) { (void)fd; }
static int child_opaque(int fd) {
  (void)fd;
  return 0;
}
static int search_path(int64_t *val) {
  (void)val;
  return ENOSYS;
}
static int signals_open(int64_t set, int64_t *val) {
  (void)val;
  return weir_dev_signal_set(set) ? ENOSYS : EINVAL;
}
static int find_program(int fd, const char *name, size_t n, int64_t *val) {
  (void)fd, (void)name, (void)n, (void)val;
  return ENOSYS;
}
void weir_dev_children_end(void) {}
#endif

/* CLOSE (decisions 4137, 4155, 4508), every descriptor's: under `sync` (a write through it that no
 * sync covers, rt.c's `fd_sync_take`) its data is brought to the device first (`fs_datasync`),
 * then it is closed; the first error of the two. A device file or a pipe has no disk behind it, of
 * which the sync says EINVAL: no error here. A close interrupted by a signal has still closed on
 * Linux and Darwin, so EINTR is no error. */
int weir_dev_fs_close(int fd, int sync) {
  int err = map_close(fd);
  child_close(fd);
  if (sync && fs_datasync(fd) < 0 && errno != EINVAL && !err) err = errno;
  if (weir_dev_close(fd) < 0 && errno != EINTR && !err) err = errno;
  return err;
}

/* The directories handed to the program by name (`weir_dev_preopen`), each held open for the run:
 * written before the first op, read only after. */
typedef struct {
  char *name;
  size_t n;
  int fd;
} Preopen;
static Preopen *g_preopens;
static size_t g_npreopens;

int weir_dev_preopen(const char *name, size_t n, const char *path) {
  for (size_t i = 0; i < g_npreopens; i++) {
    if (g_preopens[i].n == n && memcmp(g_preopens[i].name, name, n) == 0) return EEXIST;
  }
  int fd = open(path, O_DIRECTORY | O_RDONLY | O_CLOEXEC);
  if (fd < 0) return errno;
  g_preopens = xrealloc(g_preopens, (g_npreopens + 1) * sizeof *g_preopens);
  char *copy = xcalloc(1, n + 1);
  memcpy(copy, name, n);
  g_preopens[g_npreopens++] = (Preopen){copy, n, fd};
  return 0;
}

/* The program's arguments, NULL-terminated (`weir_dev_args`): each hands the directory part of the
 * path it names. */
static char **g_args;

void weir_dev_args(char **args, const char *path) {
  g_args = args;
#if defined(__linux__)
  g_path = path;
#else
  (void)path;
#endif
}

/* The length of path `p`'s directory part, a prefix of it, 0 for a bare name: what precedes its
 * last component, or the whole path where that is `.` or `..` or the path is slashes alone.
 * Trailing slashes are no part of it. `std::fs::named` and the driver's `directory_part` split
 * alike. */
static size_t directory_part(const char *p) {
  size_t end = strlen(p);
  while (end > 1 && p[end - 1] == '/') end--;
  size_t at = end;
  while (at > 0 && p[at - 1] != '/') at--;
  size_t last = end - at;
  if (last == 0 || (last == 1 && p[at] == '.') || (last == 2 && p[at] == '.' && p[at + 1] == '.')) return end;
  while (at > 1 && p[at - 1] == '/') at--;
  return at;
}

/* The path argument `i` names, or with `value` what follows its first `=` (`--out=/tmp/x`), NULL
 * when it has none. */
static const char *arg_path(size_t i, int value) {
  const char *eq = value ? strchr(g_args[i], '=') : NULL;
  return value ? (eq ? eq + 1 : NULL) : g_args[i];
}

/* Opens the first `n` bytes of `p` as a directory: its descriptor, or -1 with `errno`. */
static int open_directory(const char *p, size_t n, int flags) {
  char *path = xcalloc(1, n + 1);
  memcpy(path, p, n);
  int fd = open(path, flags | O_DIRECTORY | O_CLOEXEC);
  int err = errno;
  free(path);
  errno = err;
  return fd;
}

/* PREOPEN: a new descriptor of the directory handed under `name`, by `--dir` or as the directory
 * part of a path an argument names, or the open's errno; EACCES for any other name, found without
 * asking the kernel, so it says nothing of what is there. A new open directory, not a `dup`
 * sharing the held one's offset, which LIST rewinds (`g_list_locks`). */
static int fs_preopen(const char *name, size_t n, int64_t *val) {
  for (size_t i = 0; i < g_npreopens; i++) {
    if (g_preopens[i].n == n && memcmp(g_preopens[i].name, name, n) == 0) {
      int d = openat(g_preopens[i].fd, ".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
      if (d < 0) return errno;
      *val = d;
      return 0;
    }
  }
  for (size_t i = 0; n && g_args && g_args[i]; i++) {
    for (int value = 0; value < 2; value++) {
      const char *p = arg_path(i, value);
      if (!p || directory_part(p) != n || memcmp(p, name, n) != 0) continue;
      int d = open_directory(p, n, O_RDONLY);
      if (d < 0) return errno;
      *val = d;
      return 0;
    }
  }
  return EACCES;
}

#if !defined(__APPLE__)
/* The metadata record (systems.md §27.3, `WEIR_DEV_STAT_FIELDS`) of `st` into `b`: the statx mask
 * bits the record carries, and a birth time only where the file system keeps one. */
static void fs_record(uint8_t *b, const struct statx *st) {
  uint32_t mask = st->stx_mask & WEIR_DEV_STAT_MASK_ALL;
  memset(b, 0, WEIR_DEV_STAT_LEN);
#define PUT(f, v) weir_dev_put_le(b, WEIR_DEV_STAT_##f, WEIR_DEV_STAT_##f##_W, (uint64_t)(v))
  PUT(MASK, mask);
  PUT(MODE, st->stx_mode);
  PUT(NLINK, st->stx_nlink);
  PUT(UID, st->stx_uid);
  PUT(GID, st->stx_gid);
  PUT(BLKSIZE, st->stx_blksize);
  PUT(INO, st->stx_ino);
  PUT(SIZE, st->stx_size);
  PUT(BLOCKS, st->stx_blocks);
  PUT(DEV, makedev(st->stx_dev_major, st->stx_dev_minor));
  PUT(RDEV, makedev(st->stx_rdev_major, st->stx_rdev_minor));
  PUT(ATIME_SEC, st->stx_atime.tv_sec);
  PUT(ATIME_NSEC, st->stx_atime.tv_nsec);
  PUT(MTIME_SEC, st->stx_mtime.tv_sec);
  PUT(MTIME_NSEC, st->stx_mtime.tv_nsec);
  PUT(CTIME_SEC, st->stx_ctime.tv_sec);
  PUT(CTIME_NSEC, st->stx_ctime.tv_nsec);
  if (mask & STATX_BTIME) {
    PUT(BTIME_SEC, st->stx_btime.tv_sec);
    PUT(BTIME_NSEC, st->stx_btime.tv_nsec);
  }
#undef PUT
}

/* FSTAT: the record of what `fd` names, a socket's included, into `b`; ERANGE when its `cap`
 * bytes are short of it, once the call succeeded (the interpreter's order). */
static int fs_stat(int fd, uint8_t *b, uint64_t cap) {
  struct statx st;
  if (statx(fd, "", AT_EMPTY_PATH | AT_STATX_SYNC_AS_STAT, STATX_BASIC_STATS | STATX_BTIME, &st) < 0)
    return errno;
  if (cap < WEIR_DEV_STAT_LEN) return ERANGE;
  fs_record(b, &st);
  return 0;
}

/* STATAT: `path` opened beneath `dir` as an O_PATH descriptor, its last link followed unless
 * `follow` is 0 (O_PATH | O_NOFOLLOW opens a link itself, and a trailing slash follows it as
 * the interpreter's walk does), then its record; `statx` has no RESOLVE_BENEATH. One name needs
 * none unless it is a link to follow: a lookup that follows nothing finds it in `dir` or nowhere,
 * whatever others rename meanwhile, so one `statx` answers it. A link is then looked up anew, and
 * the answer is what the name is by then. */
static int fs_statat(int dir, char *s, size_t n, int64_t follow, uint8_t *b, uint64_t cap) {
  FsPath p;
  int err = fs_split(&p, s, n);
  if (err) return err;
  if (fs_one_name(&p)) {
    struct statx st;
    int how = AT_SYMLINK_NOFOLLOW | AT_NO_AUTOMOUNT | AT_STATX_SYNC_AS_STAT;
    if (statx(dir, s, how, STATX_BASIC_STATS | STATX_BTIME, &st) < 0) return errno;
    if (!follow || !S_ISLNK(st.stx_mode)) {
      if (cap < WEIR_DEV_STAT_LEN) return ERANGE;
      fs_record(b, &st);
      return 0;
    }
  }
  int fd = fs_beneath(dir, s, O_PATH | O_CLOEXEC | (follow ? 0 : O_NOFOLLOW), 0);
  if (fd < 0) return errno;
  err = fs_stat(fd, b, cap);
  close(fd);
  return err;
}

/* READLINKAT: `path` opened beneath `dir` as an O_PATH | O_NOFOLLOW descriptor (a trailing `/`
 * follows its last link, and a `..` above `dir` is EXDEV, as everywhere), then read with an empty
 * name, which answers ENOENT for anything but a link: EINVAL then, readlink(2)'s for a non-link.
 * One name is read from `dir` itself, as STATAT's is.
 * ERANGE when the target does not fit with a byte to spare (readlink(2) truncates silently, and
 * refuses a buffer of 0 bytes with EINVAL, so a link is read into one byte then). */
static int fs_readlink(int dir, char *s, size_t n, uint8_t *b, uint64_t cap, int64_t *val) {
  FsPath p;
  int err = fs_split(&p, s, n);
  if (err) return err;
  int name = fs_one_name(&p);
  int fd = name ? dir : fs_beneath(dir, s, O_PATH | O_NOFOLLOW | O_CLOEXEC, 0);
  if (fd < 0) return errno;
  char one;
  ssize_t r = readlinkat(fd, name ? s : "", cap ? (char *)b : &one, cap ? (size_t)cap : 1);
  err = r >= 0 ? ((uint64_t)r >= cap ? ERANGE : 0) : !name && errno == ENOENT ? EINVAL : errno;
  if (!name) close(fd);
  if (!err) *val = r;
  return err;
}
#else
/* Linux's `makedev` of Darwin's device number `d` (major its top 8 bits, minor its low 24), as
 * the interpreter writes it: std/fs.weir's `dev` and `rdev` are Linux's encoding. */
static uint64_t fs_linux_dev(dev_t d) {
  uint64_t ma = (uint32_t)d >> 24, mi = (uint32_t)d & 0xffffff;
  return (ma << 8) | ((mi & 0xffff00) << 12) | (mi & 0xff);
}

/* The metadata record (systems.md §27.3, `WEIR_DEV_STAT_FIELDS`) of `st` into `b`: every field,
 * a birth time included (Darwin's `stat` always has one, as the interpreter's `created`). */
static void fs_record(uint8_t *b, const struct stat *st) {
  memset(b, 0, WEIR_DEV_STAT_LEN);
#define PUT(f, v) weir_dev_put_le(b, WEIR_DEV_STAT_##f, WEIR_DEV_STAT_##f##_W, (uint64_t)(v))
  PUT(MASK, WEIR_DEV_STAT_MASK_ALL);
  PUT(MODE, st->st_mode);
  PUT(NLINK, st->st_nlink);
  PUT(UID, st->st_uid);
  PUT(GID, st->st_gid);
  PUT(BLKSIZE, st->st_blksize);
  PUT(INO, st->st_ino);
  PUT(SIZE, st->st_size);
  PUT(BLOCKS, st->st_blocks);
  PUT(DEV, fs_linux_dev(st->st_dev));
  PUT(RDEV, fs_linux_dev(st->st_rdev));
  PUT(ATIME_SEC, st->st_atimespec.tv_sec);
  PUT(ATIME_NSEC, st->st_atimespec.tv_nsec);
  PUT(MTIME_SEC, st->st_mtimespec.tv_sec);
  PUT(MTIME_NSEC, st->st_mtimespec.tv_nsec);
  PUT(CTIME_SEC, st->st_ctimespec.tv_sec);
  PUT(CTIME_NSEC, st->st_ctimespec.tv_nsec);
  PUT(BTIME_SEC, st->st_birthtimespec.tv_sec);
  PUT(BTIME_NSEC, st->st_birthtimespec.tv_nsec);
#undef PUT
}

/* FSTAT: the record of what `fd` names, a socket's included, into `b`; ERANGE when its `cap`
 * bytes are short of it, once the call succeeded (the interpreter's order). */
static int fs_stat(int fd, uint8_t *b, uint64_t cap) {
  struct stat st;
  if (fstat(fd, &st) < 0) return errno;
  if (cap < WEIR_DEV_STAT_LEN) return ERANGE;
  fs_record(b, &st);
  return 0;
}

/* `p` resolved beneath `dir` with last step `last` (`fs_walk`): a path of names (`fs_plain`) by
 * the directory leading to it (`fs_parent`) and its last name, unless that is a link to follow,
 * which the walk resolves from the start. */
static int fs_resolve(int dir, FsPath *p, FsLast last, void *ctx) {
  if (fs_plain(p->s)) {
    int pd, owned;
    int err = fs_parent(dir, p, &pd, &owned);
    if (err) return err;
    err = last(pd, p->s + p->start, 0, ctx);
    if (owned) close(pd);
    if (err != FS_LINK) return err;
  }
  return fs_walk(dir, p->s, last, ctx);
}

typedef struct {
  int follow;
  struct stat st;
} FsStatAt;

/* STATAT's last step: the entry's own `fstatat`, its link followed under `follow` or a `/`, and
 * ENOTDIR for anything but a directory under a `/`. */
static int fs_last_stat(int pd, const char *name, int dir, void *ctx) {
  FsStatAt *a = ctx;
  if (fstatat(pd, name, &a->st, AT_SYMLINK_NOFOLLOW) < 0) return errno;
  if (S_ISLNK(a->st.st_mode) && (a->follow || dir)) return FS_LINK;
  if (dir && !S_ISDIR(a->st.st_mode)) return ENOTDIR;
  return 0;
}

/* STATAT: `path` resolved beneath `dir` (`fs_resolve`), its last link followed unless `follow`
 * is 0 (a trailing slash follows it as the interpreter's walk does), then its record. */
static int fs_statat(int dir, char *s, size_t n, int64_t follow, uint8_t *b, uint64_t cap) {
  FsPath p;
  int err = fs_split(&p, s, n);
  if (err) return err;
  FsStatAt a = {.follow = follow != 0};
  err = fs_resolve(dir, &p, fs_last_stat, &a);
  if (err) return err;
  if (cap < WEIR_DEV_STAT_LEN) return ERANGE;
  fs_record(b, &a.st);
  return 0;
}

typedef struct {
  uint8_t *b;
  uint64_t cap;
  ssize_t n;
} FsReadLink;

/* READLINKAT's last step: the link read, EINVAL for an entry that is none (readlink(2)'s); under
 * a `/` the link followed, and what it reaches never a link: EINVAL for a directory, ENOTDIR
 * else. ERANGE when the target does not fit with a byte to spare (readlink(2) truncates silently,
 * and refuses a buffer of 0 bytes with EINVAL, so a link is read into one byte then). */
static int fs_last_readlink(int pd, const char *name, int dir, void *ctx) {
  FsReadLink *a = ctx;
  if (dir) {
    struct stat st;
    if (fstatat(pd, name, &st, AT_SYMLINK_NOFOLLOW) < 0) return errno;
    if (S_ISLNK(st.st_mode)) return FS_LINK;
    return S_ISDIR(st.st_mode) ? EINVAL : ENOTDIR;
  }
  char one;
  a->n = readlinkat(pd, name, a->cap ? (char *)a->b : &one, a->cap ? (size_t)a->cap : 1);
  if (a->n < 0) return errno;
  return (uint64_t)a->n >= a->cap ? ERANGE : 0;
}

/* READLINKAT: `path` resolved beneath `dir` (`fs_resolve`), its last link read, not followed
 * unless a `/` follows it; a `..` above `dir` is EXDEV, as everywhere. */
static int fs_readlink(int dir, char *s, size_t n, uint8_t *b, uint64_t cap, int64_t *val) {
  FsPath p;
  int err = fs_split(&p, s, n);
  if (err) return err;
  FsReadLink a = {b, cap, 0};
  err = fs_resolve(dir, &p, fs_last_readlink, &a);
  if (!err) *val = a.n;
  return err;
}
#endif

/* SYMLINKAT: `path` beneath `dir` made a link to `target`, which is checked as a path is (NUL
 * EINVAL, empty ENOENT, absolute EXDEV) but never resolved. */
static int fs_symlink(int dir, char *target, size_t nt, char *s, size_t n) {
  FsPath t, p;
  int err = fs_split(&t, target, nt);
  if (!err) err = fs_split(&p, s, n);
  if (err) return err;
  if (fs_dots(&p)) return EINVAL;
  int pd, owned;
  err = fs_parent(dir, &p, &pd, &owned);
  if (err) return err;
#if defined(__APPLE__)
  /* `name/`, which Darwin may follow as a link: Linux makes nothing, EEXIST for a name taken and
   * ENOENT for a free one. */
  if (p.end < p.n) {
    struct stat st;
    p.s[p.end] = '\0';
    err = fstatat(pd, p.s + p.start, &st, AT_SYMLINK_NOFOLLOW) == 0 ? EEXIST : errno;
  } else
#endif
  if (symlinkat(target, pd, p.s + p.start) < 0) err = errno;
  if (owned) close(pd);
  return err;
}

/* Both the file pool and the blocking calls use the interpreter's positional_err order. */
static ssize_t fs_at(const WeirDevOp *op) {
  int fd = (int)op->fd;
#if defined(__APPLE__)
  if (op->len > (uint64_t)(INT64_MAX - op->x)) {
    if (lseek(fd, 0, SEEK_CUR) >= 0) errno = EINVAL;
    return -1;
  }
#endif
#if defined(__APPLE__)
  /* Darwin's pwrite goes where it is told even through O_APPEND, unlike Linux's. */
  if (op->op == WEIR_DEV_WRITE_AT) {
    int fl = fcntl(fd, F_GETFL);
    if (fl >= 0 && (fl & O_APPEND) && lseek(fd, 0, SEEK_CUR) >= 0) return write(fd, op->buf, (size_t)op->len);
  }
#endif
  ssize_t n = op->op == WEIR_DEV_READ_AT ? pread(fd, op->buf, (size_t)op->len, (off_t)op->x)
                                         : pwrite(fd, op->buf, (size_t)op->len, (off_t)op->x);
#if defined(__APPLE__)
  /* Darwin checks access before seekability on a pipe. Probe only on the error path. */
  if (n < 0 && errno == EBADF) {
    if (lseek(fd, 0, SEEK_CUR) >= 0 || errno != ESPIPE) errno = EBADF;
  }
#endif
  return n;
}

int64_t weir_dev_fs_at(const WeirDevOp *op) {
  ssize_t n = fs_at(op);
  return n < 0 ? -errno : n;
}

/* The epoll and kqueue backends run READ_AT and WRITE_AT on the pool too. */
/* Whether the process gave up what its root does not hold. */
static int confined;

int weir_dev_confined(void) { return confined; }

int weir_dev_fs_run(const WeirDevOp *op, int64_t *val) {
  int fd = (int)op->fd;
  int err = 0;
  *val = 0;
  switch (op->op) {
  case WEIR_DEV_CWD: {
    int d = open(".", O_DIRECTORY | O_RDONLY | O_CLOEXEC);
    if (d < 0) err = errno;
    else *val = d;
    break;
  }
  case WEIR_DEV_PREOPEN:
    err = fs_preopen((const char *)op->buf, (size_t)op->len, val);
    break;
  case WEIR_DEV_OPENAT:
    err = fs_open(fd, (char *)op->buf, (size_t)op->len, op->x, op->y, val);
    break;
  case WEIR_DEV_MKDIRAT:
  case WEIR_DEV_REMOVEAT:
    err = fs_entry(op->op, fd, (char *)op->buf, (size_t)op->len, op->x);
    break;
  case WEIR_DEV_RENAMEAT:
    err = fs_rename(fd, (char *)op->buf, (size_t)op->len, (char *)op->buf2, (size_t)op->len2, op->x);
    break;
  case WEIR_DEV_LINKAT:
    err = fs_link(fd, (char *)op->buf, (size_t)op->len, (char *)op->buf2, (size_t)op->len2);
    break;
  case WEIR_DEV_SET_SIZE:
    err = fs_set_size(fd, op->x, op->y);
    break;
  case WEIR_DEV_LOCK:
    err = fs_lock(fd, op->x);
    break;
  case WEIR_DEV_SIZE:
    err = child_opaque(fd) ? EBADF : fs_size(fd, val);
    break;
  case WEIR_DEV_SPAWN:
    err = child_spawn(fd, (int)op->x, (uint8_t *)op->buf, (size_t)op->len, val);
    break;
  case WEIR_DEV_CHILD_PIPE:
    err = child_pipe(fd, op->x, val);
    break;
  case WEIR_DEV_KILL:
    err = child_kill(fd, op->x);
    break;
  case WEIR_DEV_SEARCH_PATH:
    err = search_path(val);
    break;
  case WEIR_DEV_FIND_PROGRAM:
    err = find_program(fd, (const char *)op->buf, (size_t)op->len, val);
    break;
  case WEIR_DEV_SIGNALS:
    err = signals_open(op->x, val);
    break;
  case WEIR_DEV_LIST:
    err = fs_list(fd, (uint8_t *)op->buf, op->len, (uint64_t)op->x, val);
    break;
  case WEIR_DEV_SYNC:
    if (fs_datasync(fd) < 0) err = errno;
    break;
  case WEIR_DEV_STATAT:
    err = fs_statat(fd, (char *)op->buf, (size_t)op->len, op->x, (uint8_t *)op->buf2, op->len2);
    if (!err) *val = WEIR_DEV_STAT_LEN;
    break;
  case WEIR_DEV_FSTAT:
    err = child_opaque(fd) ? EBADF : fs_stat(fd, (uint8_t *)op->buf, op->len);
    if (!err) *val = WEIR_DEV_STAT_LEN;
    break;
  case WEIR_DEV_READLINKAT:
    err = fs_readlink(fd, (char *)op->buf, (size_t)op->len, (uint8_t *)op->buf2, op->len2, val);
    break;
  case WEIR_DEV_SYMLINKAT:
    err = fs_symlink(fd, (char *)op->buf, (size_t)op->len, (char *)op->buf2, (size_t)op->len2);
    break;
  case WEIR_DEV_CLOSE:
    err = weir_dev_fs_close(fd, op->y != 0);
    break;
  case WEIR_DEV_READ_AT:
  case WEIR_DEV_WRITE_AT:
    for (;;) {
      ssize_t r = fs_at(op);
      if (r >= 0) {
        *val = r;
        break;
      }
      if (errno != EINTR) {
        err = errno;
        break;
      }
    }
    break;
  default:
    fatal("fs_run: not a file op", 0);
  }
  /* After the op, so that a listing read before its change never passes for one read after. */
  if ((op->op == WEIR_DEV_OPENAT && (op->x & WEIR_DEV_O_CREATE)) || op->op == WEIR_DEV_MKDIRAT ||
      op->op == WEIR_DEV_REMOVEAT || op->op == WEIR_DEV_RENAMEAT || op->op == WEIR_DEV_SYMLINKAT ||
      op->op == WEIR_DEV_LINKAT)
    __atomic_add_fetch(&g_list_changes, 1, __ATOMIC_ACQ_REL);
  if (err) {
    *val = err;
    return -1;
  }
  return 1;
}

#endif

#if !defined(WEIR_DEV_REACTOR)
/* Whether `op` runs on the file pool: every file op, a CLOSE that brings a file's data to the
 * device first, and on the readiness backends, whose wait on a regular file never blocks, READ_AT
 * and WRITE_AT (decision 4134). Called once the worker is ready, so the backend is chosen. */
static int pooled(const WeirDevOp *op) {
  if (weir_dev_file_op(op->op)) return 1;
  /* A child's close waits for it to end. */
  if (op->op == WEIR_DEV_CLOSE) return op->y != 0 || weir_dev_child((int)op->fd);
  return backend() != BACKEND_URING && (op->op == WEIR_DEV_READ_AT || op->op == WEIR_DEV_WRITE_AT);
}

/* ---- the file pool (decision 4134) ----
 *
 * POOL_THREADS threads, started at the first pooled op, take jobs in submission order and run
 * each as its blocking call (`fs_run`), then post its completion to the submitting worker's
 * `posted` list and wake it (`weir_dev_wake`), as a kernel completion would; the worker's next
 * reap moves it to its completion queue. A job owns copies of its paths; its buffer (LIST, READ_AT,
 * WRITE_AT) is the op's device loan, held until the completion is reaped. A posted job is never
 * cancelled: its completion stands (R-Device clause 6). */
#define POOL_THREADS 4

struct Job {
  Job *next;
  int worker;
  uint64_t key;
  WeirDevOp op;
  int64_t ok, val;
  char paths[]; /* the op's paths, each NUL-terminated */
};

static pthread_mutex_t g_pool_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_pool_cond = PTHREAD_COND_INITIALIZER;
static Job *g_jobs, *g_jobs_tail; /* waiting jobs, oldest first, under g_pool_lock */
static int g_pool_threads;        /* threads started, written under g_pool_lock (atomic store) */
/* 1 once a worker kept an io_uring, whose async workers may share the descriptor table (atomic). */
static int g_ring_made;

#if defined(__APPLE__)
void weir_dev_keep_cpus(void) {}
void weir_dev_keep_name(void) {}
void weir_dev_look(WeirLooks *l) {
  l->named = pthread_getname_np(pthread_self(), l->name, sizeof l->name) == 0;
  l->cpus_len = 0;
}
void weir_dev_resemble(const WeirLooks *l) {
  if (l->named) pthread_setname_np(l->name);
}
static void thread_settle(const char *name) { pthread_setname_np(name); }
#else
/* The CPUs the process started with, kept before a thread is first pinned, when each still has them:
 * 0 not kept, 1 being kept, 2 kept, 3 unknown (atomic). */
static uint8_t g_cpus[1024];
static long g_cpus_len;
static int g_cpus_kept;

void weir_dev_keep_cpus(void) {
  int was = 0;
  if (__atomic_compare_exchange_n(&g_cpus_kept, &was, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_ACQUIRE)) {
    g_cpus_len = syscall(SYS_sched_getaffinity, 0, sizeof g_cpus, g_cpus);
    __atomic_store_n(&g_cpus_kept, g_cpus_len > 0 ? 2 : 3, __ATOMIC_RELEASE);
  }
  while (__atomic_load_n(&g_cpus_kept, __ATOMIC_ACQUIRE) == 1) sched_yield();
}

static char g_name[16];
static int g_name_kept; /* as `g_cpus_kept` */

void weir_dev_keep_name(void) {
  int was = 0;
  if (__atomic_compare_exchange_n(&g_name_kept, &was, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_ACQUIRE)) {
    prctl(PR_GET_NAME, g_name, 0, 0, 0);
    __atomic_store_n(&g_name_kept, 2, __ATOMIC_RELEASE);
  }
}

void weir_dev_look(WeirLooks *l) {
  l->named = __atomic_load_n(&g_name_kept, __ATOMIC_ACQUIRE) != 0;
  if (l->named) prctl(PR_GET_NAME, l->name, 0, 0, 0);
  l->cpus_len = 0;
  if (__atomic_load_n(&g_cpus_kept, __ATOMIC_ACQUIRE)) {
    long n = syscall(SYS_sched_getaffinity, 0, sizeof l->cpus, l->cpus);
    if (n > 0) l->cpus_len = n;
  }
}

void weir_dev_resemble(const WeirLooks *l) {
  if (l->named) prctl(PR_SET_NAME, l->name, 0, 0, 0);
  else if (__atomic_load_n(&g_name_kept, __ATOMIC_ACQUIRE) == 2) prctl(PR_SET_NAME, g_name, 0, 0, 0);
  if (l->cpus_len) syscall(SYS_sched_setaffinity, 0, (size_t)l->cpus_len, l->cpus);
  else if (__atomic_load_n(&g_cpus_kept, __ATOMIC_ACQUIRE) == 2) {
    syscall(SYS_sched_setaffinity, 0, (size_t)g_cpus_len, g_cpus);
  }
}

/* A thread of ours works for every thread of the program, so it has neither the name nor the CPUs of the
 * one whose op started it. */
static void thread_settle(const char *name) {
  prctl(PR_SET_NAME, name, 0, 0, 0);
  if (__atomic_load_n(&g_cpus_kept, __ATOMIC_ACQUIRE) == 2) {
    syscall(SYS_sched_setaffinity, 0, (size_t)g_cpus_len, g_cpus);
  }
}
#endif

/* Hands the finished job `j` to its worker. */
static void job_post(Job *j) {
  j->next = NULL;
  Worker *w = &g_workers[j->worker];
  pthread_mutex_lock(&w->posted_lock);
  if (w->posted_tail) w->posted_tail->next = j;
  else w->posted_head = j;
  w->posted_tail = j;
  /* Published before `sleeping` is read (`weir_dev_wake`), as the owner sets `sleeping` before
   * it reads `nposted`: one of the two sees the other. */
  __atomic_store_n(&w->nposted, w->nposted + 1, __ATOMIC_SEQ_CST);
  int worker = j->worker;
  pthread_mutex_unlock(&w->posted_lock);
  weir_dev_wake(worker);
}

#if defined(__APPLE__)
static int thread_made(pthread_attr_t *at, void *(*body)(void *)) {
  pthread_t t;
  return pthread_create(&t, at, body, NULL);
}
#else
/* On a stack mapped here, a page below it that no access is allowed to: glibc (2.44) keeps the one it
 * maps for a thread the kernel refuses for good, and every op asks again. */
#define THREAD_STACK ((size_t)8 << 20)

static int thread_made(pthread_attr_t *at, void *(*body)(void *)) {
  size_t page = (size_t)getpagesize();
  char *lo = mmap(NULL, THREAD_STACK + page, PROT_READ | PROT_WRITE,
                  MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_STACK, -1, 0);
  if (lo == (char *)MAP_FAILED) return ENOMEM;
  pthread_t t;
  int err = mprotect(lo, page, PROT_NONE) == 0 ? 0 : errno;
  if (!err) err = pthread_attr_setstack(at, lo + page, THREAD_STACK);
  if (!err) err = pthread_create(&t, at, body, NULL);
  if (err) munmap(lo, THREAD_STACK + page);
  return err;
}
#endif

/* Starts a detached thread at `body`, 0 or an errno. It takes no signal: they go to the program's
 * threads. */
static int thread_start(void *(*body)(void *)) {
  sigset_t all, old;
  sigfillset(&all);
  pthread_sigmask(SIG_SETMASK, &all, &old);
  pthread_attr_t at;
  pthread_attr_init(&at);
  pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
  int err = thread_made(&at, body);
  pthread_attr_destroy(&at);
  pthread_sigmask(SIG_SETMASK, &old, NULL);
  return err;
}

static void *pool_main(void *arg) {
  (void)arg;
  thread_settle("weir-files");
  for (;;) {
    pthread_mutex_lock(&g_pool_lock);
    while (!g_jobs) pthread_cond_wait(&g_pool_cond, &g_pool_lock);
    Job *j = g_jobs;
    g_jobs = j->next;
    if (!g_jobs) g_jobs_tail = NULL;
    pthread_mutex_unlock(&g_pool_lock);
    int64_t val = 0;
    j->ok = weir_dev_fs_run(&j->op, &val) == 1;
    j->val = val;
    job_post(j);
  }
  return NULL;
}

/* Starts the pool's threads, under g_pool_lock; 0 once one runs, else pthread_create's errno. */
static int pool_start(void) {
  int err = 0;
  while (g_pool_threads < POOL_THREADS && !(err = thread_start(pool_main)))
    __atomic_store_n(&g_pool_threads, g_pool_threads + 1, __ATOMIC_RELEASE);
  return g_pool_threads > 0 ? 0 : err;
}

/* Hands `op` under `key` to the pool, its paths copied; where the system has no thread for the pool,
 * runs it here. */
static void pool_post(Worker *w, int worker, uint64_t key, const WeirDevOp *op) {
  int paths = weir_dev_paths(op->op);
  size_t n1 = paths & 1 ? (size_t)op->len + 1 : 0;
  size_t n2 = paths & 2 ? (size_t)op->len2 + 1 : 0;
  Job *j = xcalloc(1, sizeof *j + n1 + n2);
  j->worker = worker;
  j->key = key;
  j->op = *op;
  if (n1) {
    memcpy(j->paths, op->buf, n1 - 1);
    j->op.buf = j->paths;
  }
  if (n2) {
    memcpy(j->paths + n1, op->buf2, n2 - 1);
    j->op.buf2 = j->paths + n1;
  }
  pthread_mutex_lock(&g_pool_lock);
  int staffed = g_pool_threads > 0 || pool_start() == 0;
  if (staffed) {
    if (g_jobs_tail) g_jobs_tail->next = j;
    else g_jobs = j;
    g_jobs_tail = j;
    pthread_cond_signal(&g_pool_cond);
  }
  pthread_mutex_unlock(&g_pool_lock);
  if (!staffed) {
    int64_t val = 0;
    int ok = weir_dev_fs_run(&j->op, &val) == 1;
    cq_push(w, key, ok, val);
    free(j);
  }
}

/* Moves the pool's completions posted to `w` to its completion queue; owner only. */
static void pool_drain(Worker *w) {
  if (!__atomic_load_n(&w->nposted, __ATOMIC_SEQ_CST)) return;
  pthread_mutex_lock(&w->posted_lock);
  Job *j = w->posted_head;
  w->posted_head = w->posted_tail = NULL;
  __atomic_store_n(&w->nposted, 0, __ATOMIC_SEQ_CST);
  pthread_mutex_unlock(&w->posted_lock);
  while (j) {
    Job *next = j->next;
    cq_push(w, j->key, j->ok, j->val);
    free(j);
    j = next;
  }
}

/* ---- look-ups of names (RESOLVE, systems.md §28.5) ----
 *
 * `getaddrinfo` blocks for as long as a server lets it and cannot be stopped, so it runs on
 * threads of its own, LOOK_THREADS at most at work, and a file op waits for none of them. Every
 * look-up is over WEIR_DEV_LOOK_NS after it began, or at its `until`: `look_clock` then answers it, and a
 * thread still in the call is lost, to which another may be started in its place, LOOK_LOST at
 * most. A lost thread that comes back finds its look-up answered and touches nothing of the
 * caller's: it has a copy of the name, what the call found is its own, and the records are
 * written to the op's buffer under `g_look_lock` by the one that answers. */
#define LOOK_THREADS 4
#define LOOK_LOST 28

typedef struct Look Look;
struct Look {
  Look *next;   /* in `g_looks`, the unanswered ones by `due`, by age where they are equal */
  int64_t due;  /* on NOW's clock */
  Job *job;     /* its completion's, NULL for a caller that waits in `look_here` */
  uint8_t *to;  /* the caller's buffer, until it is answered */
  uint64_t cap;
  int refs;     /* the list's, the thread's in the call, the caller's in `look_here` */
  int taken, answered, ok;
  int late;     /* the errno at `due`: ETIMEDOUT at the op's `until`, else EAGAIN */
  int64_t val;
  char name[];
};

static pthread_mutex_t g_look_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_look_work = PTHREAD_COND_INITIALIZER; /* one to take */
static pthread_cond_t g_look_said = PTHREAD_COND_INITIALIZER; /* one answered, for `look_here` */
static pthread_cond_t g_look_first;                           /* a first one, for `look_clock` */
/* Under g_look_lock: the unanswered look-ups, and the threads at work or idle, those idle, and those
 * lost. */
static Look *g_looks;
static int g_look_live, g_look_idle, g_look_lost;
static int g_look_clock; /* 1 once `look_clock` runs; read by `weir_dev_table_shared` (atomic) */

/* The errno of `getaddrinfo`'s answer `r`. */
static int resolve_err(int r) {
  switch (r) {
  case EAI_NONAME:
#if defined(EAI_NODATA) && EAI_NODATA != EAI_NONAME
  case EAI_NODATA:
#endif
#if defined(EAI_ADDRFAMILY)
  case EAI_ADDRFAMILY:
#endif
    return ENOENT;
  case EAI_AGAIN: return EAGAIN;
  case EAI_MEMORY: return ENOMEM;
  case EAI_SYSTEM: return errno;
  default: return EIO;
  }
}

static void look_drop(Look *l) {
  if (--l->refs == 0) free(l);
}

/* Answers `l`, under g_look_lock. */
static void look_answer(Look *l, int err, int64_t n) {
  Look **at = &g_looks;
  while (*at != l) at = &(*at)->next;
  *at = l->next;
  l->answered = 1;
  l->ok = !err;
  l->val = err ? err : n;
  if (l->job) {
    l->job->ok = l->ok;
    l->job->val = l->val;
    job_post(l->job);
  } else {
    pthread_cond_broadcast(&g_look_said);
  }
  look_drop(l);
}

static Look *look_next(void) {
  Look *l = g_looks;
  while (l && l->taken) l = l->next;
  return l;
}

/* The addresses of `all` as `*to`, the caller's to free; how many. */
static int look_found(const struct addrinfo *all, WeirDevAddr **to) {
  int n = 0;
  for (const struct addrinfo *a = all; a; a = a->ai_next) n++;
  *to = xcalloc((size_t)n + 1, sizeof **to);
  n = 0;
  for (const struct addrinfo *a = all; a; a = a->ai_next) {
    WeirDevAddr *at = &(*to)[n];
    if (a->ai_family == AF_INET) {
      at->family = WEIR_DEV_ADDR_IPV4;
      memcpy(at->ip, &((const struct sockaddr_in *)(const void *)a->ai_addr)->sin_addr, 4);
    } else if (a->ai_family == AF_INET6) {
      const struct sockaddr_in6 *six = (const void *)a->ai_addr;
      at->family = WEIR_DEV_ADDR_IPV6;
      memcpy(at->ip, &six->sin6_addr, 16);
      at->scope = six->sin6_scope_id;
    } else {
      continue;
    }
    n++;
  }
  return n;
}

static void *look_main(void *arg) {
  (void)arg;
  thread_settle("weir-names");
  pthread_mutex_lock(&g_look_lock);
  for (;;) {
    Look *l;
    while (!(l = look_next())) {
      g_look_idle++;
      pthread_cond_wait(&g_look_work, &g_look_lock);
      g_look_idle--;
    }
    l->taken = 1;
    l->refs++;
    pthread_mutex_unlock(&g_look_lock);
    const struct addrinfo want = {.ai_family = AF_UNSPEC, .ai_socktype = SOCK_STREAM};
    struct addrinfo *all = NULL;
    WeirDevAddr *found = NULL;
    int n = 0, r = getaddrinfo(l->name, NULL, &want, &all), err = r ? resolve_err(r) : 0;
    if (!r) {
      n = look_found(all, &found);
      freeaddrinfo(all);
      if (n == 0) err = ENOENT;
    }
    pthread_mutex_lock(&g_look_lock);
    int late = l->answered;
    if (!late) {
      if (!err) err = weir_dev_addrs_write(l->to, l->cap, found, n);
      look_answer(l, err, n);
    }
    look_drop(l);
    free(found);
    if (late) {
      g_look_lost--;
      if (g_look_live >= LOOK_THREADS) break;
      g_look_live++;
    }
  }
  pthread_mutex_unlock(&g_look_lock);
  return NULL;
}

/* Starts a thread for each look-up that none waits to take, as many as may be; 0, or an errno where
 * none is at work. Under g_look_lock. */
static int look_staff(void) {
  int more = -g_look_idle, err = 0;
  for (const Look *l = g_looks; l; l = l->next) more += !l->taken;
  for (; more > 0 && g_look_live < LOOK_THREADS && g_look_live + g_look_lost < LOOK_THREADS + LOOK_LOST; more--) {
    if ((err = thread_start(look_main))) break;
    g_look_live++;
  }
  return g_look_live + g_look_lost > 0 ? 0 : err;
}

static void *look_clock(void *arg) {
  (void)arg;
  thread_settle("weir-names");
  pthread_mutex_lock(&g_look_lock);
  for (;;) {
    Look *l = g_looks;
    if (!l) {
      pthread_cond_wait(&g_look_first, &g_look_lock);
      continue;
    }
    int64_t now = weir_dev_now();
    if (now < l->due) {
#if defined(__APPLE__)
      struct timespec left = ns_to_ts(l->due - now);
      pthread_cond_timedwait_relative_np(&g_look_first, &g_look_lock, &left);
#else
      struct timespec due = ns_to_ts(l->due);
      pthread_cond_timedwait(&g_look_first, &g_look_lock, &due);
#endif
      continue;
    }
    if (l->taken) {
      g_look_live--;
      g_look_lost++;
    }
    look_answer(l, l->late, 0);
    look_staff();
  }
  return NULL;
}

/* A look-up that needs nobody asked: 1 with `*ok` and `*val`, else 0. */
static int look_known(const WeirDevOp *op, int64_t *ok, int64_t *val) {
  WeirDevAddr own[2];
  int n = weir_dev_numeric(op->buf, op->len, own);
  if (n == 0) n = weir_dev_localhost(op->buf, op->len, own);
  if (n == 0 && weir_dev_confined()) n = -ENOSYS;
  if (n == 0) return 0;
  int err = n < 0 ? -n : weir_dev_addrs_write(op->buf2, op->len2, own, n);
  *ok = !err;
  *val = err ? err : n;
  return 1;
}

/* Begins the look-up `op`, whose completion is `job` or NULL: it, or NULL and `*err`. Leaves
 * g_look_lock held with it. */
static Look *look_begin(const WeirDevOp *op, Job *job, int *err) {
  Look *l = xcalloc(1, sizeof *l + (size_t)op->len + 1);
  memcpy(l->name, op->buf, (size_t)op->len);
  l->to = op->buf2;
  l->cap = op->len2;
  l->job = job;
  l->refs = 1;
  pthread_mutex_lock(&g_look_lock);
  *err = 0;
  if (!g_look_clock) {
    pthread_condattr_t at;
    pthread_condattr_init(&at);
#if !defined(__APPLE__)
    pthread_condattr_setclock(&at, CLOCK_MONOTONIC);
#endif
    pthread_cond_init(&g_look_first, &at);
    pthread_condattr_destroy(&at);
    *err = thread_start(look_clock);
    if (!*err) __atomic_store_n(&g_look_clock, 1, __ATOMIC_RELEASE);
  }
  int64_t until = weir_dev_until(op->op, op->x, op->y);
  l->due = weir_dev_now() + WEIR_DEV_LOOK_NS;
  l->late = until <= l->due ? ETIMEDOUT : EAGAIN;
  if (until < l->due) l->due = until;
  Look **at = &g_looks;
  while (*at && (*at)->due <= l->due) at = &(*at)->next;
  l->next = *at;
  *at = l;
  if (!*err) *err = look_staff();
  if (*err) {
    *at = l->next;
    pthread_mutex_unlock(&g_look_lock);
    free(l);
    return NULL;
  }
  if (g_looks == l) pthread_cond_signal(&g_look_first);
  pthread_cond_signal(&g_look_work);
  return l;
}

/* The look-up `op` of `w` under `key`. */
static void look_post(Worker *w, int worker, uint64_t key, const WeirDevOp *op) {
  int64_t ok, val;
  if (look_known(op, &ok, &val)) {
    cq_push(w, key, ok, val);
    return;
  }
  Job *j = xcalloc(1, sizeof *j);
  j->worker = worker;
  j->key = key;
  int err;
  if (look_begin(op, j, &err)) {
    pthread_mutex_unlock(&g_look_lock);
    return;
  }
  free(j);
  cq_push(w, key, 0, err);
}

/* The look-up `op` of a thread with no worker, which waits for it: 1 and its value, or 0 and an
 * errno. */
static int look_here(const WeirDevOp *op, int64_t *val) {
  int64_t ok;
  if (look_known(op, &ok, val)) return (int)ok;
  int err;
  Look *l = look_begin(op, NULL, &err);
  if (!l) {
    *val = err;
    return 0;
  }
  l->refs++;
  while (!l->answered) pthread_cond_wait(&g_look_said, &g_look_lock);
  *val = l->val;
  int done = l->ok;
  look_drop(l);
  pthread_mutex_unlock(&g_look_lock);
  return done;
}

/* A file op run as a blocking call on the calling thread: its paths copied into this thread's
 * buffers. */
static _Thread_local char *tl_path[2];
static _Thread_local size_t tl_path_cap[2];

static char *tl_copy(int i, const void *src, size_t n) {
  if (n + 1 > tl_path_cap[i]) {
    size_t c = tl_path_cap[i] * 2 > n + 1 ? tl_path_cap[i] * 2 : n + 1;
    tl_path[i] = xrealloc(tl_path[i], c);
    tl_path_cap[i] = c;
  }
  if (n) memcpy(tl_path[i], src, n);
  tl_path[i][n] = '\0';
  return tl_path[i];
}

static int fs_run_here(const WeirDevOp *op, int64_t *val) {
  WeirDevOp c = *op;
  int paths = weir_dev_paths(op->op);
  if (paths & 1) c.buf = tl_copy(0, op->buf, (size_t)op->len);
  if (paths & 2) c.buf2 = tl_copy(1, op->buf2, (size_t)op->len2);
  return weir_dev_fs_run(&c, val);
}

/* CONNECT: a non-blocking connect, then (after RD_OUT) SO_ERROR and getpeername. */
static int connect_step(Entry *e, int64_t *val) {
  if (!e->started) {
    int err = conn_socket(e);
    if (err) {
      *val = err;
      return -1;
    }
    e->started = 1;
    if (connect(e->fd, &e->sa.any, e->salen) == 0) {
      *val = e->fd;
      return 1;
    }
    if (errno == EINPROGRESS || errno == EINTR) {
      e->wait = RD_OUT;
      return 0;
    }
    *val = errno;
    weir_dev_close(e->fd);
    return -1;
  }
  int err = 0;
  socklen_t len = sizeof err;
  if (getsockopt(e->fd, SOL_SOCKET, SO_ERROR, &err, &len) < 0) err = errno;
  if (err) {
    *val = err;
    weir_dev_close(e->fd);
    return -1;
  }
  SysAddr peer;
  socklen_t pl = sizeof peer;
  if (getpeername(e->fd, &peer.any, &pl) < 0) {
    if (errno == ENOTCONN) {
      e->wait = RD_OUT;
      return 0;
    }
    *val = errno;
    weir_dev_close(e->fd);
    return -1;
  }
  *val = e->fd;
  return 1;
}

/* RECV or SEND of `op`'s descriptor once the kernel said it is no socket (ENOTSOCK): as recv(2)
 * answers, where it is a child's (`weir_dev_child_io`). */
static ssize_t child_step(const WeirDevOp *op) {
  int64_t n = weir_dev_child_io(op);
  if (n >= 0) return (ssize_t)n;
  errno = (int)-n;
  return -1;
}

/* SEND_TO: the datagram's length, or -1 and errno. */
static ssize_t send_to(const WeirDevOp *op) {
  SysAddr to, own;
  socklen_t n = addr_sent(op->buf2, op->len2, &to), m = sizeof own;
  ssize_t r = sendto((int)op->fd, op->buf, (size_t)op->len, MSG_NOSIGNAL, &to.any, n);
  if (r >= 0 || errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR) return r;
  /* A kernel says of an IPv4 address to an IPv6 socket that there is no way there, or EINVAL. */
  int err = errno;
  if (getsockname((int)op->fd, &own.any, &m) == 0 && own.any.sa_family != to.any.sa_family &&
      (own.any.sa_family == AF_INET || own.any.sa_family == AF_INET6))
    err = EAFNOSUPPORT;
  errno = err;
  return -1;
}

/* RECV_FROM: the datagram's own length, its sender's record in `buf2`, or -1 and errno. */
static ssize_t recv_from(const WeirDevOp *op) {
  /* A connection's bytes have no sender, and are not to be lost for it. */
  if (!fd_datagrams((int)op->fd)) {
    if (sock_datagrams((int)op->fd) >= 0) errno = EINVAL;
    return -1;
  }
  SysAddr by;
  WeirDevAddr a;
#if defined(__linux__)
  socklen_t n = sizeof by;
  ssize_t r = recvfrom((int)op->fd, op->buf, (size_t)op->len, MSG_TRUNC, &by.any, &n);
#else
  /* Darwin tells that one was cut and not by how much; what it says of the next one before may be of
   * another receiver's. */
  int whole = 0;
  socklen_t n = sizeof whole;
  getsockopt((int)op->fd, SOL_SOCKET, SO_NREAD, &whole, &n);
  struct iovec part = {op->buf, (size_t)op->len};
  struct msghdr m = {.msg_name = &by, .msg_namelen = sizeof by, .msg_iov = &part, .msg_iovlen = 1};
  ssize_t r = recvmsg((int)op->fd, &m, 0);
  n = m.msg_namelen;
  if (r >= 0 && (m.msg_flags & MSG_TRUNC)) r = whole > r ? whole : r + 1;
#endif
  if (r < 0) return -1;
  int err = n == 0 ? EINVAL : addr_of_sys(&by, &a);
  if (err) {
    errno = err;
    return -1;
  }
  weir_dev_addr_write(op->buf2, op->len2, &a);
  return r;
}

/* One attempt at any op except TIMEOUT. Returns 1 done (*val the result), -1 failed (*val errno),
 * 0 would block (e->wait the RD_ events to wait for, e->fd the fd). */
static int step(Entry *e, int64_t *val) {
  const WeirDevOp *op = &e->op;
  int fd = (int)op->fd;
  for (;;) {
    ssize_t n = -1;
    uint32_t need = 0;
    switch (op->op) {
    case WEIR_DEV_RECV:
      n = recv(fd, op->buf, (size_t)op->len, 0);
      if (n < 0 && errno == ENOTSOCK) n = child_step(op);
      need = RD_IN;
      break;
    case WEIR_DEV_SEND:
      n = send(fd, op->buf, (size_t)op->len, MSG_NOSIGNAL);
      if (n < 0 && errno == ENOTSOCK) n = child_step(op);
      need = RD_OUT;
      break;
    case WEIR_DEV_READ_AT:
    case WEIR_DEV_WRITE_AT:
      n = weir_dev_fs_at(op);
      if (n < 0) {
        errno = (int)-n;
        n = -1;
      }
      need = op->op == WEIR_DEV_READ_AT ? RD_IN : RD_OUT;
      break;
    case WEIR_DEV_ACCEPT:
      n = dev_accept(fd);
      need = RD_IN;
      break;
    case WEIR_DEV_SEND_TO:
      n = send_to(op);
      need = RD_OUT;
      break;
    case WEIR_DEV_RECV_FROM:
      n = recv_from(op);
      need = RD_IN;
      break;
    case WEIR_DEV_POLL: {
      struct pollfd p = {.fd = fd, .events = (short)op->x};
      n = poll(&p, 1, 0);
      if (n > 0) {
        if (p.revents & POLLNVAL) { /* not an open fd: EBADF, as io_uring's POLL_ADD answers */
          *val = EBADF;
          return -1;
        }
        if ((p.revents & POLLIN) && weir_dev_child(fd) && !weir_dev_child_ready(fd)) n = 0;
      }
      if (n > 0) {
        *val = p.revents;
        return 1;
      }
      if (n == 0) {
        e->wait = (uint32_t)op->x;
        return 0;
      }
      break;
    }
    case WEIR_DEV_CONNECT:
      return connect_step(e, val);
    default:
      return sync_step(e, val);
    }
    if (n >= 0) {
      *val = n;
      return 1;
    }
    if (errno == EINTR) continue;
    if (errno == EAGAIN || errno == EWOULDBLOCK) {
      e->wait = need;
      return 0;
    }
    *val = errno;
    return -1;
  }
}

static int is_sync(int64_t op) {
  return op == WEIR_DEV_CLOSE || op == WEIR_DEV_LISTEN || op == WEIR_DEV_BIND || op == WEIR_DEV_SHUTDOWN ||
         op == WEIR_DEV_SOCKNAME || op == WEIR_DEV_SET_OPTION || op == WEIR_DEV_GET_OPTION;
}

/* TIMEOUT, and PARK_TIMEOUT's timer, which rt.c completes `true` when a wake came first. */
static int is_timer(int64_t op) {
  return op == WEIR_DEV_TIMEOUT || op == WEIR_DEV_PARK_TIMEOUT;
}

static void complete_now(Worker *w, uint64_t key, const WeirDevOp *op) {
  Entry t;
  entry_of(&t, 0, op);
  t.fd = (int)op->fd;
  int64_t val = 0;
  int r = step(&t, &val);
  assert(r != 0);
  cq_push(w, key, r == 1, val);
}

/* ---- the readiness backend: epoll on Linux, kqueue on macOS ---- */

/* TIMEOUT. A timer is an entry on the worker's deadline heap, not a timerfd: under EMFILE a
 * timerfd_create fails, and a program that backs off when accept fails EMFILE would then never
 * wait. `ep_reap` bounds its wait by the earliest deadline and completes the timers due. */

/* NOW, and the readiness timers' clock. */
int64_t weir_dev_now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int64_t weir_dev_realtime(void) {
  struct timespec t;
  clock_gettime(CLOCK_REALTIME, &t);
  int64_t ns;
  if (__builtin_mul_overflow((int64_t)t.tv_sec, INT64_C(1000000000), &ns) ||
      __builtin_add_overflow(ns, (int64_t)t.tv_nsec, &ns)) {
    return t.tv_sec < 0 ? INT64_MIN : INT64_MAX;
  }
  return ns;
}

/* GETRANDOM: glibc's getrandom(3), the getrandom(2) system call (through the vDSO where the
 * kernel and libc have it), flags 0: the urandom source, which blocks only until the kernel's pool
 * is first seeded. A call may fill less than asked (above 256 bytes, on a signal), so it loops.
 * macOS: getentropy(2), the kernel's generator, at most 256 bytes a call. */
int weir_dev_getrandom(void *b, uint64_t len) {
  uint8_t *p = b;
#if defined(__APPLE__)
  while (len > 0) {
    size_t n = len < 256 ? (size_t)len : 256;
    if (getentropy(p, n) != 0) return errno;
    p += n;
    len -= n;
  }
#else
  while (len > 0) {
    ssize_t n = getrandom(p, len, 0);
    if (n < 0) {
      if (errno == EINTR) continue;
      return errno;
    }
    p += n;
    len -= (uint64_t)n;
  }
#endif
  return 0;
}

static int timer_before(const Entry *a, const Entry *b) {
  return a->due < b->due || (a->due == b->due && a->seq < b->seq);
}

static void timer_place(Worker *w, uint32_t i, Entry *e) {
  w->timers[i] = e;
  e->heap_at = i;
}

/* Restores the heap order around index i, whose entry was just placed. */
static void timer_sift(Worker *w, uint32_t i) {
  Entry *e = w->timers[i];
  while (i > 0 && timer_before(e, w->timers[(i - 1) / 2])) {
    timer_place(w, i, w->timers[(i - 1) / 2]);
    i = (i - 1) / 2;
  }
  for (;;) {
    uint32_t c = 2 * i + 1;
    if (c >= w->ntimers) break;
    if (c + 1 < w->ntimers && timer_before(w->timers[c + 1], w->timers[c])) c++;
    if (!timer_before(w->timers[c], e)) break;
    timer_place(w, i, w->timers[c]);
    i = c;
  }
  timer_place(w, i, e);
}

static void timer_remove(Worker *w, Entry *e) {
  uint32_t i = e->heap_at;
  Entry *last = w->timers[--w->ntimers];
  if (last == e) return;
  timer_place(w, i, last);
  timer_sift(w, i);
}

/* Puts `e` on the deadline heap, due at `due`. */
static void timer_add(Worker *w, Entry *e, int64_t due) {
  if (w->ntimers == w->timer_cap) {
    w->timer_cap = w->timer_cap ? 2 * w->timer_cap : 64;
    w->timers = xrealloc(w->timers, w->timer_cap * sizeof *w->timers);
  }
  e->timed = 1;
  e->due = due;
  e->seq = w->timer_seq++;
  timer_place(w, w->ntimers++, e);
  timer_sift(w, e->heap_at);
}

static void ep_timer(Worker *w, uint64_t key, const WeirDevOp *op) {
  if (op->x <= 0) {
    cq_push(w, key, 1, 0);
    return;
  }
  Entry *e = entry_alloc(w);
  e->key = key;
  e->kind = K_TIMER;
  e->op = *op;
  e->fd = -1;
  int64_t now = weir_dev_now();
  hash_insert(w, e);
  timer_add(w, e, op->x > INT64_MAX - now ? INT64_MAX : now + op->x);
}

/* The one try more an op gets once its deadline is there: `step`'s answer, ETIMEDOUT where it would
 * still block. A CONNECT's socket is closed then. One begun only now gets a second look: a
 * connection to this host is made by the time connect(2) returns, which says EINPROGRESS. */
static int step_last(Entry *e, int64_t *val) {
  int fresh = e->op.op == WEIR_DEV_CONNECT && !e->started;
  int r = step(e, val);
  if (r == 0 && fresh) r = step(e, val);
  if (r != 0) return r;
  if (e->op.op == WEIR_DEV_CONNECT) weir_dev_close(e->fd);
  *val = ETIMEDOUT;
  return -1;
}

/* Completes every timer and wait whose deadline has passed, earliest first. */
static void ep_timers_fire(Worker *w) {
  if (w->ntimers == 0) return;
  int64_t now = weir_dev_now();
  while (w->ntimers > 0 && w->timers[0]->due <= now) {
    Entry *e = w->timers[0];
    uint64_t key = e->key;
    int64_t val = 0;
    int r = 1;
    if (e->kind == K_STEP) {
      r = step_last(e, &val);
      watch_learn(w, e, r < 0 && val == ETIMEDOUT ? 0 : r, val);
    }
    retire(w, e);
    cq_push(w, key, r == 1, val);
  }
}

/* A blocking reap's wait in nanoseconds: until the earliest deadline and until `until` (monotonic
 * ns; INT64_MAX: none), 0 once either passed, -1 (no limit) with neither. `rd_wait` rounds it up,
 * so a timer never fires early. */
static int64_t ep_wait_ns(Worker *w, int64_t until) {
  if (w->ntimers == 0 && until == INT64_MAX) return -1;
  int64_t now = weir_dev_now();
  int64_t left = INT64_MAX;
  if (w->ntimers > 0) left = w->timers[0]->due - now;
  if (until != INT64_MAX && until - now < left) left = until - now;
  return left > 0 ? left : 0;
}

/* A close drops the fd's epoll or kqueue registration, so entries waiting on it can never
 * complete: they fail ECANCELED first, then the close itself runs. */
static void ep_close(Worker *w, uint64_t key, const WeirDevOp *op) {
  int fd = (int)op->fd;
  if (fd >= 0 && (uint32_t)fd < w->wcap) {
    Watch *wt = &w->watch[fd];
    while (wt->head) {
      Entry *e = wt->head;
      uint64_t k = e->key;
      retire(w, e);
      cq_push(w, k, 0, ECANCELED);
    }
    wt->reg = 0;
    wt->ready = 0;
  }
  complete_now(w, key, op);
}

/* Whether the fd a readiness entry waits on is its own, to close when it ends unfinished: a
 * CONNECT's socket. */
static int owns_fd(const Entry *e) {
  return e->kind == K_STEP && e->op.op == WEIR_DEV_CONNECT;
}

static void ep_submit(Worker *w, uint64_t key, const WeirDevOp *op) {
  if (op->op == WEIR_DEV_CLOSE) {
    ep_close(w, key, op);
    return;
  }
  if (is_sync(op->op)) {
    complete_now(w, key, op);
    return;
  }
  if (is_timer(op->op)) {
    ep_timer(w, key, op);
    return;
  }
  Entry t;
  entry_of(&t, key, op);
  t.kind = K_STEP;
  t.fd = (int)op->fd;
  int64_t val = 0;
  uint32_t need = 0;
  if (op->op == WEIR_DEV_SEND || op->op == WEIR_DEV_SEND_TO) need = RD_OUT;
  if (op->op == WEIR_DEV_RECV || op->op == WEIR_DEV_RECV_FROM || op->op == WEIR_DEV_ACCEPT) need = RD_IN;
  int r;
  int missing = need && watch_missing(w, t.fd, need);
  if (missing) {
    t.wait = need;
    r = 0;
  } else {
    r = step(&t, &val);
    watch_learn(w, &t, r, val);
  }
  int64_t until = INT64_MAX;
  if (r == 0) {
    until = weir_dev_until(op->op, op->x, op->y);
    if (until != INT64_MAX && until <= weir_dev_now()) {
      /* One not tried yet is: something may have come that no event told of. */
      val = ETIMEDOUT;
      r = missing || op->op == WEIR_DEV_CONNECT ? step_last(&t, &val) : -1;
    }
  }
  if (r != 0) {
    cq_push(w, key, r == 1, val);
    return;
  }
  Entry *e = entry_alloc(w);
  *e = t;
  hash_insert(w, e);
  if (until != INT64_MAX) timer_add(w, e, until);
  wl_push(w, e);
  int err = watch_sync(w, e->fd);
  if (err) {
    int fd = e->fd;
    int owned = owns_fd(e);
    retire(w, e);
    if (owned) weir_dev_close(fd);
    cq_push(w, key, 0, err);
  }
}

/* A cancelled entry completes ECANCELED; its fd stays registered, unless it is the entry's own. */
static void ep_cancel(Worker *w, Entry *e) {
  int fd = e->fd;
  int owned = owns_fd(e);
  uint64_t key = e->key;
  retire(w, e);
  if (owned) weir_dev_close(fd);
  cq_push(w, key, 0, ECANCELED);
}

/* Fails every entry waiting on fd with err, when the registration cannot be made. */
static void fail_watch(Worker *w, int fd, int err) {
  Watch *wt = &w->watch[fd];
  while (wt->head) {
    Entry *e = wt->head;
    uint64_t key = e->key;
    int owned = owns_fd(e);
    retire(w, e);
    if (owned) weir_dev_close(fd);
    cq_push(w, key, 0, err);
  }
  wt->reg = 0;
}

/* An edge for an fd nothing here waits on only records its readiness: the fd may be served by
 * another worker now (its task was stolen), which may close it at any time, so this worker makes no
 * call on it. Its registration here lapses with the close (`watch_sync` sees the generation). */
static void ep_fd_event(Worker *w, ReadyEvent event) {
  if (event.fd >= w->wcap) return;
  int fd = (int)event.fd;
  uint32_t ev = event.bits;
  Watch *wt = &w->watch[fd];
  wt->ready |= ev;
  if (!wt->head) return;
  Entry *e = wt->head;
  while (e) {
    Entry *next = e->wnext;
    if (ev & (e->wait | RD_ERR | RD_HUP)) {
      int64_t val = 0;
      int r;
      if (event.error && owns_fd(e)) {
        /* CONNECT may never get another edge if the event consumed SO_ERROR. */
        val = event.error;
        weir_dev_close(e->fd);
        r = -1;
      } else {
        r = step(e, &val);
      }
      watch_learn(w, e, r, val);
      if (r != 0) {
        uint64_t key = e->key;
        retire(w, e);
        cq_push(w, key, r == 1, val);
      }
    }
    e = next;
  }
  int err = watch_sync(w, fd);
  if (err) fail_watch(w, fd, err);
}

static int ep_reap(Worker *w, WeirDevCqe *out, int max, int64_t until) {
  pool_drain(w);
  int n = cq_drain(w, out, max);
  int woke = 0;
  for (;;) {
    int64_t wait = (until && n == 0 && !woke) ? ep_wait_ns(w, until) : 0;
    int nev = rd_wait(w, wait);
    if (nev < 0 && errno != EINTR) fatal(RD_WAIT_CALL, errno);
    for (int i = 0; i < nev; i++) {
      ReadyEvent event = rd_event(w, i);
      if (event.fd == EP_WAKE) {
        wake_drain(w->efd);
        woke = 1;
      } else {
        ep_fd_event(w, event);
      }
    }
    ep_timers_fire(w);
    pool_drain(w);
    n += cq_drain(w, out + n, max - n);
    if (!until || n > 0 || woke || (until != INT64_MAX && weir_dev_now() >= until)) break;
  }
  return n;
}

/* ---- io_uring backend (Linux) ---- */

#if defined(__linux__)

static int uring_enter(Uring *u, unsigned to_submit, unsigned min_complete, unsigned flags) {
  for (;;) {
    long r = syscall(__NR_io_uring_enter, u->fd, to_submit, min_complete, flags, NULL, (size_t)0);
    if (r >= 0) return (int)r;
    if (errno != EINTR) return -errno;
  }
}

static void uring_close(Uring *u) {
  if (u->sqes) munmap(u->sqes, u->sqes_len);
  if (u->cq_map && u->cq_map != u->sq_map) munmap(u->cq_map, u->cq_len);
  if (u->sq_map) munmap(u->sq_map, u->sq_len);
  if (u->fd >= 0) close(u->fd);
  u->sqes = NULL;
  u->cq_map = NULL;
  u->sq_map = NULL;
  u->fd = -1;
}

/* Returns 0 or -errno. Flags first; a kernel without them is retried bare. */
static int uring_setup(Uring *u) {
  memset(u, 0, sizeof *u);
  u->fd = -1;
  struct io_uring_params p;
  memset(&p, 0, sizeof p);
  p.flags = IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN;
  long fd = syscall(__NR_io_uring_setup, URING_ENTRIES, &p);
  if (fd < 0 && errno == EINVAL) {
    memset(&p, 0, sizeof p);
    fd = syscall(__NR_io_uring_setup, URING_ENTRIES, &p);
  }
  if (fd < 0) return -errno;
  u->fd = (int)fd;
  if (!(p.features & IORING_FEAT_NODROP)) {
    uring_close(u);
    return -ENOSYS;
  }
  u->sq_len = p.sq_off.array + p.sq_entries * sizeof(uint32_t);
  u->cq_len = p.cq_off.cqes + p.cq_entries * sizeof(struct io_uring_cqe);
  u->sqes_len = p.sq_entries * sizeof(struct io_uring_sqe);
  /* With IORING_FEAT_SINGLE_MMAP one mapping holds both rings and must cover the larger; cq_map
   * then aliases sq_map (see uring_close). */
  int single = (p.features & IORING_FEAT_SINGLE_MMAP) != 0;
  if (single && u->cq_len > u->sq_len) u->sq_len = u->cq_len;
  u->sq_map = mmap(NULL, u->sq_len, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, u->fd,
                   IORING_OFF_SQ_RING);
  if (u->sq_map == MAP_FAILED) {
    u->sq_map = NULL;
    int err = errno;
    uring_close(u);
    return -err;
  }
  if (single) {
    u->cq_map = u->sq_map;
  } else {
    u->cq_map = mmap(NULL, u->cq_len, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, u->fd,
                     IORING_OFF_CQ_RING);
    if (u->cq_map == MAP_FAILED) {
      u->cq_map = NULL;
      int err = errno;
      uring_close(u);
      return -err;
    }
  }
  void *sqes = mmap(NULL, u->sqes_len, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, u->fd,
                    IORING_OFF_SQES);
  if (sqes == MAP_FAILED) {
    int err = errno;
    uring_close(u);
    return -err;
  }
  u->sqes = sqes;
  u->sq_flags = (uint32_t *)(u->sq_map + p.sq_off.flags);
  u->sq_head = (uint32_t *)(u->sq_map + p.sq_off.head);
  u->sq_tail = (uint32_t *)(u->sq_map + p.sq_off.tail);
  u->sq_array = (uint32_t *)(u->sq_map + p.sq_off.array);
  u->cq_head = (uint32_t *)(u->cq_map + p.cq_off.head);
  u->cq_tail = (uint32_t *)(u->cq_map + p.cq_off.tail);
  u->cqes = (struct io_uring_cqe *)(u->cq_map + p.cq_off.cqes);
  u->cq_mask = *(uint32_t *)(u->cq_map + p.cq_off.ring_mask);
  u->sq_entries = p.sq_entries;
  for (uint32_t i = 0; i < p.sq_entries; i++) u->sq_array[i] = i;
  u->local_tail = *u->sq_tail;
  u->pending = 0;
  return 0;
}

static void uring_submit_pending(Worker *w, unsigned min, unsigned flags);

/* Entry to the SQE slot the next publish fills. A full submission queue is submitted first; the
 * kernel then consumes it, so the slot is free. */
static struct io_uring_sqe *sqe_get(Worker *w) {
  Uring *u = &w->u;
  if (u->local_tail - __atomic_load_n(u->sq_head, __ATOMIC_ACQUIRE) >= u->sq_entries) {
    uring_submit_pending(w, 0, 0);
  }
  struct io_uring_sqe *s = &u->sqes[u->local_tail & (u->sq_entries - 1)];
  memset(s, 0, sizeof *s);
  return s;
}

static void uring_commit_until(Worker *w, Entry *e, struct io_uring_sqe *s, int64_t until);

static void uring_complete(Worker *w, uint64_t key, int32_t res) {
  if (key == WAKE_KEY) {
    w->wake_armed = 0;
    w->woke = 1;
    return;
  }
  if (key == DEADLINE_KEY) { /* a bounded reap's deadline: as a wake */
    w->deadline_at = 0;
    w->woke = 1;
    return;
  }
  if (key >> 63) return; /* a cancel request's own completion */
  Entry *e = hash_find(w, key);
  if (!e) {
    if (res < 0) cq_push(w, key, 0, -res);
    else cq_push(w, key, 1, res);
    return;
  }
  int64_t ok;
  int64_t val;
  if (res == -ECANCELED && e->timed && !e->asked) {
    /* Its deadline, not a request: the timeout and a cancel both come as ECANCELED. */
    ok = step_last(e, &val) == 1;
  } else if (e->kind == K_UPOLL && res >= 0) {
    int r = step(e, &val);
    if (r == 0 && !e->asked) {
      /* Another op took what there was. It waits on, by the next reap (`uring_poll_again`). */
      e->fnext = w->u.again;
      w->u.again = e;
      return;
    }
    ok = r == 1;
    if (r == 0) val = ECANCELED;
  } else if (e->kind == K_UOP || e->kind == K_UPOLL) {
    ok = res >= 0;
    val = res >= 0 ? res : -res;
    /* The kernel tells a peer's shutdown (POLLRDHUP) unasked too, which poll(2) does not. */
    if (ok && e->op.op == WEIR_DEV_POLL) val &= e->op.x | WEIR_DEV_POLL_UNASKED;
  } else if (e->kind == K_UCONNECT) {
    if (res < 0) {
      weir_dev_close(e->fd);
      ok = 0;
      val = -res;
    } else {
      ok = 1;
      val = e->fd;
    }
  } else { /* K_UTIMEOUT: the kernel reports the elapsed timeout as -ETIME */
    ok = res < 0 && res != -ETIME ? 0 : 1;
    val = ok ? 0 : -res;
  }
  retire(w, e);
  cq_push(w, key, ok, val);
}

static void uring_drain(Worker *w) {
  Uring *u = &w->u;
  uint32_t head = *u->cq_head;
  uint32_t tail = __atomic_load_n(u->cq_tail, __ATOMIC_ACQUIRE);
  while (head != tail) {
    const struct io_uring_cqe *c = &u->cqes[head & u->cq_mask];
    uint64_t key = c->user_data;
    int32_t res = c->res;
    head++;
    uring_complete(w, key, res);
  }
  __atomic_store_n(u->cq_head, head, __ATOMIC_RELEASE);
}

/* Publishes the SQE filled by the caller. The SQE is submitted by the owner's next reap (see
 * `uring_submit_pending`), not per op: a submit syscall under `rt_lock` would stall the other
 * workers. */
static void uring_commit(Worker *w) {
  Uring *u = &w->u;
  __atomic_store_n(u->sq_tail, ++u->local_tail, __ATOMIC_RELEASE);
  u->pending++;
}

/* Submits the published SQEs; with `flags` (GETEVENTS) it also waits for `min` completions in the
 * same enter. A busy ring is drained into the completion queue and retried; a partial submit is
 * retried. Any other failure aborts (see the file comment). */
static void uring_submit_pending(Worker *w, unsigned min, unsigned flags) {
  Uring *u = &w->u;
  for (;;) {
    int r = uring_enter(u, u->pending, min, flags);
    if (r >= 0) {
      u->pending -= (unsigned)r;
      if (u->pending == 0) return;
      continue;
    }
    if (r == -EBUSY || r == -EAGAIN) {
      /* Overflowed CQEs reach the ring only through an enter with GETEVENTS. */
      int f = uring_enter(u, 0, 0, IORING_ENTER_GETEVENTS);
      if (f < 0 && f != -EBUSY && f != -EAGAIN) fatal("io_uring_enter(GETEVENTS)", -f);
      uring_drain(w);
      continue;
    }
    fatal("io_uring_enter", -r);
  }
}

static void uring_arm_wake(Worker *w) {
  struct io_uring_sqe *s = sqe_get(w);
  s->opcode = IORING_OP_READ;
  s->fd = w->efd;
  s->addr = (uint64_t)(uintptr_t)&w->wake_buf;
  s->len = sizeof w->wake_buf;
  s->user_data = WAKE_KEY;
  w->wake_armed = 1;
  uring_commit(w);
}

static void uring_timeout(Worker *w, uint64_t key, const WeirDevOp *op) {
  if (op->x <= 0) {
    cq_push(w, key, 1, 0);
    return;
  }
  Entry *e = entry_alloc(w);
  e->key = key;
  e->op = *op;
  e->kind = K_UTIMEOUT;
  e->ts = ns_to_ts(op->x);
  hash_insert(w, e);
  struct io_uring_sqe *s = sqe_get(w);
  s->opcode = IORING_OP_TIMEOUT;
  s->addr = (uint64_t)(uintptr_t)&e->ts;
  s->len = 1;
  s->user_data = key;
  uring_commit(w);
}

/* Publishes `s`, the entry `sqe_get` gave for the op of `e`, to end at `until` (INT64_MAX: when it
 * does): a timeout at that instant is linked behind it, which the kernel arms once it tried the op
 * and which cancels it. One enter takes both, since a chain ends with the enter that took its head,
 * so there is room for both first; `s` is not published yet and stays where it is. */
static void uring_commit_until(Worker *w, Entry *e, struct io_uring_sqe *s, int64_t until) {
  if (until == INT64_MAX) {
    uring_commit(w);
    return;
  }
  Uring *u = &w->u;
  if (u->local_tail + 1 - __atomic_load_n(u->sq_head, __ATOMIC_ACQUIRE) >= u->sq_entries) {
    uring_submit_pending(w, 0, 0);
  }
  e->timed = 1;
  e->ts = ns_to_ts(until);
  s->flags = IOSQE_IO_LINK;
  uring_commit(w);
  s = sqe_get(w);
  s->opcode = IORING_OP_LINK_TIMEOUT;
  s->addr = (uint64_t)(uintptr_t)&e->ts;
  s->len = 1;
  s->timeout_flags = IORING_TIMEOUT_ABS;
  s->user_data = LINK_TAG;
  uring_commit(w);
}

static void uring_connect(Worker *w, uint64_t key, const WeirDevOp *op) {
  Entry *e = entry_alloc(w);
  e->key = key;
  e->op = *op;
  e->kind = K_UCONNECT;
  int err = conn_socket(e);
  if (err) {
    entry_free(w, e);
    cq_push(w, key, 0, err);
    return;
  }
  e->started = 1;
  hash_insert(w, e);
  struct io_uring_sqe *s = sqe_get(w);
  s->opcode = IORING_OP_CONNECT;
  s->fd = e->fd;
  s->addr = (uint64_t)(uintptr_t)&e->sa;
  s->off = e->salen;
  s->user_data = key;
  uring_commit_until(w, e, s, weir_dev_until(op->op, op->x, op->y));
}

/* Has the ring tell when the fd of `e`, a K_UPOLL, has the events it waits for. */
static void uring_poll(Worker *w, Entry *e) {
  struct io_uring_sqe *s = sqe_get(w);
  s->opcode = IORING_OP_POLL_ADD;
  s->fd = e->fd;
  s->poll32_events = e->wait;
  s->user_data = e->key;
  uring_commit_until(w, e, s, weir_dev_until(e->op.op, e->op.x, e->op.y));
}

/* The same for each that `uring_complete` found nothing for; one asked to cancel meanwhile ends. */
static void uring_poll_again(Worker *w) {
  while (w->u.again) {
    Entry *e = w->u.again;
    w->u.again = e->fnext;
    if (e->asked) {
      uint64_t key = e->key;
      retire(w, e);
      cq_push(w, key, 0, ECANCELED);
    } else {
      uring_poll(w, e);
    }
  }
}

/* An op the ring has no op for (K_UPOLL): tried at once, and again when the fd is ready. */
static void uring_tried(Worker *w, uint64_t key, const WeirDevOp *op) {
  Entry *e = entry_alloc(w);
  e->key = key;
  e->op = *op;
  e->kind = K_UPOLL;
  e->fd = (int)op->fd;
  int64_t val = 0;
  int r = step(e, &val);
  int64_t until = weir_dev_until(op->op, op->x, op->y);
  if (r == 0 && until != INT64_MAX && until <= weir_dev_now()) {
    val = ETIMEDOUT;
    r = -1;
  }
  if (r != 0) {
    entry_free(w, e);
    cq_push(w, key, r == 1, val);
    return;
  }
  hash_insert(w, e);
  uring_poll(w, e);
}

static void uring_submit(Worker *w, uint64_t key, const WeirDevOp *op) {
  if (is_sync(op->op)) {
    /* A sync op (close above all) must not run ahead of earlier ops on the same fd: enter them. */
    if (w->u.pending) uring_submit_pending(w, 0, 0);
    complete_now(w, key, op);
    return;
  }
  if (is_timer(op->op)) {
    uring_timeout(w, key, op);
    return;
  }
  if (op->op == WEIR_DEV_CONNECT) {
    uring_connect(w, key, op);
    return;
  }
  if (op->op == WEIR_DEV_SEND_TO || op->op == WEIR_DEV_RECV_FROM) {
    uring_tried(w, key, op);
    return;
  }
  /* pread and pwrite fail ESPIPE on an fd that cannot seek (a socket, pipe or FIFO), where
   * io_uring's READ and WRITE move bytes ignoring the offset; `lseek` refuses the same fds, and a
   * closed one EBADF, as pread does. */
  if ((op->op == WEIR_DEV_READ_AT || op->op == WEIR_DEV_WRITE_AT) &&
      lseek((int)op->fd, 0, SEEK_CUR) < 0) {
    int err = errno;
    cq_push(w, key, 0, err);
    return;
  }
  if ((op->op == WEIR_DEV_RECV || op->op == WEIR_DEV_SEND || op->op == WEIR_DEV_POLL) &&
      weir_dev_child((int)op->fd)) {
    uring_tried(w, key, op);
    return;
  }
  struct io_uring_sqe *s = sqe_get(w);
  s->user_data = key;
  s->fd = (int32_t)op->fd;
  int64_t until = INT64_MAX;
  switch (op->op) {
  case WEIR_DEV_RECV:
    s->opcode = IORING_OP_RECV;
    s->addr = (uint64_t)(uintptr_t)op->buf;
    s->len = (uint32_t)op->len;
    s->msg_flags = 0;
    until = op->x;
    break;
  case WEIR_DEV_SEND:
    s->opcode = IORING_OP_SEND;
    s->addr = (uint64_t)(uintptr_t)op->buf;
    s->len = (uint32_t)op->len;
    s->msg_flags = MSG_NOSIGNAL;
    until = op->x;
    break;
  case WEIR_DEV_READ_AT:
    s->opcode = IORING_OP_READ;
    s->addr = (uint64_t)(uintptr_t)op->buf;
    s->len = (uint32_t)op->len;
    s->off = (uint64_t)op->x;
    break;
  case WEIR_DEV_WRITE_AT:
    s->opcode = IORING_OP_WRITE;
    s->addr = (uint64_t)(uintptr_t)op->buf;
    s->len = (uint32_t)op->len;
    s->off = (uint64_t)op->x;
    break;
  case WEIR_DEV_ACCEPT:
    s->opcode = IORING_OP_ACCEPT;
    s->accept_flags = SOCK_NONBLOCK | SOCK_CLOEXEC;
    until = op->x;
    break;
  case WEIR_DEV_POLL:
    s->opcode = IORING_OP_POLL_ADD;
    s->poll32_events = (uint32_t)op->x;
    until = op->y;
    break;
  default:
    fatal("io_uring_submit: unknown op", 0);
  }
  assert(op->len <= UINT32_MAX);
  if (until == INT64_MAX && op->op != WEIR_DEV_POLL) {
    uring_commit(w);
    return;
  }
  Entry *e = entry_alloc(w);
  e->key = key;
  e->op = *op;
  e->kind = K_UOP;
  e->fd = (int)op->fd;
  hash_insert(w, e);
  uring_commit_until(w, e, s, until < 0 ? 0 : until);
}

static void uring_cancel(Worker *w, uint64_t key) {
  Entry *e = hash_find(w, key);
  if (e) e->asked = 1;
  struct io_uring_sqe *s = sqe_get(w);
  s->opcode = IORING_OP_ASYNC_CANCEL;
  s->addr = key;
  s->user_data = CANCEL_TAG;
  uring_commit(w);
}

/* An absolute timeout at `until` in the ring, unless one as early is already there: its
 * completion ends the reap as a wake does (`uring_complete`). */
static void uring_arm_deadline(Worker *w, int64_t until) {
  if (w->deadline_at && w->deadline_at <= until) return;
  w->deadline_ts = ns_to_ts(until);
  w->deadline_at = until;
  struct io_uring_sqe *s = sqe_get(w);
  s->opcode = IORING_OP_TIMEOUT;
  s->addr = (uint64_t)(uintptr_t)&w->deadline_ts;
  s->len = 1;
  s->timeout_flags = IORING_TIMEOUT_ABS;
  s->user_data = DEADLINE_KEY;
  uring_commit(w);
}

static int uring_reap(Worker *w, WeirDevCqe *out, int max, int64_t until) {
  Uring *u = &w->u;
  if (!w->wake_armed) uring_arm_wake(w);
  if (until && until != INT64_MAX) uring_arm_deadline(w, until);
  uring_drain(w);
  uring_poll_again(w);
  pool_drain(w);
  int n = cq_drain(w, out, max);
  for (;;) {
    /* Overflowed CQEs reach the ring only through an enter with GETEVENTS: never block on an
     * empty ring while the kernel still holds some. */
    int overflow = __atomic_load_n(u->sq_flags, __ATOMIC_ACQUIRE) & IORING_SQ_CQ_OVERFLOW;
    unsigned min = until && n == 0 && !w->woke && !overflow ? 1 : 0;
    uring_submit_pending(w, min, IORING_ENTER_GETEVENTS);
    uring_drain(w);
    uring_poll_again(w);
    pool_drain(w);
    n += cq_drain(w, out + n, max - n);
    if (!until || n > 0 || w->woke) break;
  }
  w->woke = 0;
  return n;
}
#endif

/* ---- per-worker setup, and the public interface ---- */

static Worker *worker_of(int worker) {
  assert(g_workers);
  assert(worker >= 0 && worker < g_nworkers);
  return &g_workers[worker];
}

/* A failed ensure() of `w` with positive errno `err`, which `w` keeps unless it is exhaustion
 * (weir_dev_exhausted): descriptors or memory freed later let a later attach succeed. */
static int ensure_failed(Worker *w, int err) {
  if (!weir_dev_exhausted(err)) w->err = err;
  return err;
}

/* Creates the worker's ring, epoll or kqueue instance; called by the thread that first uses the
 * worker. On Linux the first worker to start chooses the backend unless WEIR_DEVICE forced one:
 * io_uring, or epoll for every worker when the kernel refuses io_uring. macOS has kqueue alone. */
static int ensure(Worker *w) {
  if (w->ready) return 0;
  if (!w->live) {
    /* The owner's first use, before any other thread reads the slot's descriptors or lock: a
     * waker reads `efd` only after `sleeping`, which the owner sets later, and the file pool
     * locks `posted_lock` only for a job the owner posts later. */
    w->efd = -1;
    w->epfd = -1;
#if defined(__linux__)
    w->u.fd = -1;
#endif
    pthread_mutex_init(&w->posted_lock, NULL);
    w->live = 1;
  }
  if (w->err) return w->err;
  if (w->efd < 0) {
    int fd = wake_make();
    if (fd < 0) return ensure_failed(w, -fd);
    w->efd = fd;
  }
  int b = backend();
#if defined(__linux__)
  int ring = 0;
  if (b != BACKEND_EPOLL) {
    int r = uring_setup(&w->u);
    ring = r == 0;
    if (!ring && (b == BACKEND_URING || (r != -EPERM && r != -ENOSYS))) return ensure_failed(w, -r);
    int none = BACKEND_NONE;
    __atomic_compare_exchange_n(&g_backend, &none, ring ? BACKEND_URING : BACKEND_EPOLL, 0,
                                __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    b = backend();
    if (ring && b == BACKEND_EPOLL) {
      uring_close(&w->u);
    } else if (!ring && b == BACKEND_URING) {
      return ensure_failed(w, ENOSYS); /* another worker got a ring this kernel refused this one */
    } else if (ring) {
      __atomic_store_n(&g_ring_made, 1, __ATOMIC_RELEASE);
    }
  }
#endif
  if (b != BACKEND_URING) {
    int err = rd_open(w);
    if (err) return ensure_failed(w, err);
  }
  w->ready = 1;
  return 0;
}

int weir_dev_table_shared(void) {
  return __atomic_load_n(&g_pool_threads, __ATOMIC_ACQUIRE) > 0 ||
         __atomic_load_n(&g_look_clock, __ATOMIC_ACQUIRE) ||
         __atomic_load_n(&g_ring_made, __ATOMIC_ACQUIRE);
}

/* Starts the table: no slot is touched until its first use (`ensure`). */
int weir_dev_init(int nworkers, const char *force) {
  if (g_workers) return -EALREADY;
  if (nworkers <= 0 || nworkers > WEIR_DEV_MAX_WORKERS) return -EINVAL;
#if defined(__linux__)
  int want = BACKEND_NONE;
  if (force && *force) {
    if (strcmp(force, "uring") == 0) want = BACKEND_URING;
    else if (strcmp(force, "epoll") == 0) want = BACKEND_EPOLL;
    else return -EINVAL;
  }
#else
  /* kqueue, the one backend here; Linux's names are refused as any other. */
  if (force && *force && strcmp(force, "kqueue") != 0) return -EINVAL;
  int want = BACKEND_KQUEUE;
#endif
  g_workers = g_table;
  g_nworkers = nworkers;
  g_backend = want;
  return 0;
}

/* `weir_dev_operand_err` of `op`, without a call for the ops that move bytes, ACCEPT and CLOSE. */
static __attribute__((noinline)) int operand_err_of(const WeirDevOp *op) {
  return weir_dev_operand_err(op->op, op->x, op->y, op->buf, op->len, op->buf2, op->len2);
}

static inline int operand_err(const WeirDevOp *op) {
  if ((op->op == WEIR_DEV_RECV || op->op == WEIR_DEV_SEND) && op->x == INT64_MAX) return 0;
  if ((op->op == WEIR_DEV_READ_AT || op->op == WEIR_DEV_WRITE_AT) && op->x >= 0) return 0;
  if (op->op == WEIR_DEV_CLOSE || op->op == WEIR_DEV_ACCEPT) return 0;
  return operand_err_of(op);
}

void weir_dev_submit(int worker, uint64_t key, const WeirDevOp *op) {
  Worker *w = worker_of(worker);
  int err = ensure(w);
  if (err) {
    cq_push(w, key, 0, err);
    return;
  }
  if (key >> 63) {
    cq_push(w, key, 0, EINVAL);
    return;
  }
  err = operand_err(op);
  if (err) {
    cq_push(w, key, 0, err);
    return;
  }
  if (op->op == WEIR_DEV_RESOLVE) look_post(w, worker, key, op);
  else if (pooled(op)) pool_post(w, worker, key, op);
#if defined(__linux__)
  else if (backend() == BACKEND_URING) uring_submit(w, key, op);
#endif
  else ep_submit(w, key, op);
}

int weir_dev_reap(int worker, WeirDevCqe *out, int max, int wait) {
  return weir_dev_reap_until(worker, out, max, wait ? INT64_MAX : 0);
}

int weir_dev_reap_until(int worker, WeirDevCqe *out, int max, int64_t until) {
  Worker *w = worker_of(worker);
  if (ensure(w)) return cq_drain(w, out, max);
#if defined(__linux__)
  if (backend() == BACKEND_URING) return uring_reap(w, out, max, until);
#endif
  return ep_reap(w, out, max, until);
}

void weir_dev_cancel(int worker, uint64_t key) {
  Worker *w = worker_of(worker);
  if (!w->ready) return;
#if defined(__linux__)
  if (backend() == BACKEND_URING) {
    uring_cancel(w, key);
    return;
  }
#endif
  Entry *e = hash_find(w, key);
  if (e) ep_cancel(w, e);
}

/* One write per reap wait: the wake descriptor holds the wake until the owner reaps it. The flag is
 * taken by exchange, so of several wakers one writes. A waker publishes what the owner should see
 * before it reads the flag (sequentially consistent), and the owner re-reads its conditions after
 * setting it (`weir_dev_sleep`): either the waker sees the flag and writes, or the owner sees what
 * the waker published and does not wait (decision 1240). */
void weir_dev_wake(int worker) {
  Worker *w = worker_of(worker);
  if (!__atomic_load_n(&w->sleeping, __ATOMIC_SEQ_CST)) return;
  if (!__atomic_exchange_n(&w->sleeping, 0, __ATOMIC_SEQ_CST)) return;
  wake_post(w->efd);
}

/* Marks worker `worker` as in or out of a reap wait. Only the owner calls it, around a reap. Under
 * the runtime lock its wakers need that lock, so none comes between the owner's last check and the
 * flag; a sleep in `slot_next` re-reads its conditions after setting it (`dev_pump_idle`, rt.c). */
void weir_dev_sleep(int worker, int on) {
  __atomic_store_n(&worker_of(worker)->sleeping, on, __ATOMIC_SEQ_CST);
}

/* Attaches worker `worker` to the calling thread, which then alone submits to and reaps from it:
 * creates the ring, epoll or kqueue instance (the wake descriptor comes first, on first use), then
 * drains the wake descriptor. Returns 0, or -errno. */
int weir_dev_attach(int worker) {
  Worker *w = worker_of(worker);
  int err = ensure(w);
  if (err) return -err;
  wake_drain(w->efd);
  return 0;
}

/* Releases worker `worker`, whose owner has reaped every key on it: closes the ring, epoll or
 * kqueue instance (a kqueue's registrations go with it). The wake descriptor and the buffers stay
 * for the next owner. */
void weir_dev_detach(int worker) {
  Worker *w = worker_of(worker);
  assert(w->nent == 0 && w->cq_len == 0 && !w->posted_head);
  if (w->ready) {
#if defined(__linux__)
    if (backend() == BACKEND_URING) {
      uring_close(&w->u);
    } else
#endif
    {
      close(w->epfd);
      w->epfd = -1;
      if (w->wcap) memset(w->watch, 0, w->wcap * sizeof *w->watch);
    }
  }
  w->ready = 0;
  w->wake_armed = 0;
  w->woke = 0;
  w->deadline_at = 0;
}

/* A CONNECT abandoned before it completes closes the socket it made, as `ep_cancel` does. */
static void run_abandon(Entry *e) {
  if (e->op.op == WEIR_DEV_CONNECT && e->started) weir_dev_close(e->fd);
}

/* poll(2) of the `n` descriptors `p` until `until` on NOW's clock, INT64_MAX for ever, through
 * signals: how many met an event, 0 once the clock is there, or -1 and errno. */
static int poll_until(struct pollfd *p, nfds_t n, int64_t until) {
  for (;;) {
    int r;
    if (until == INT64_MAX) {
      r = poll(p, n, -1);
    } else {
      int64_t left = until - weir_dev_now();
      if (left <= 0) return 0;
#if defined(__linux__)
      struct timespec ts = ns_to_ts(left);
      r = ppoll(p, n, &ts, NULL);
#else
      r = poll(p, n, ns_to_ms(left)); /* rounded up: the clock is read again */
#endif
    }
    if (r > 0 || (r < 0 && errno != EINTR)) return r;
  }
}

/* `weir_dev_run` of a socket's op: apart, so that one of a file or a CLOSE makes no entry. */
static __attribute__((noinline)) int64_t run_waits(const WeirDevOp *op, int64_t *val) {
  Entry e;
  entry_of(&e, 0, op);
  e.fd = (int)op->fd;
  int64_t until = weir_dev_until(op->op, op->x, op->y);
  int last = until != INT64_MAX && weir_dev_now() >= until;
  while (!last) {
    int r = step(&e, val);
    if (r != 0) return r == 1;
    struct pollfd p = {.fd = e.fd, .events = (short)e.wait};
    r = poll_until(&p, 1, until);
    if (r < 0) {
      *val = errno;
      run_abandon(&e);
      return 0;
    }
    last = r == 0;
  }
  return step_last(&e, val) == 1;
}

int64_t weir_dev_run(const WeirDevOp *op, int64_t *val) {
  /* What most blocking calls of a socket are: no deadline, and nothing to wait for. */
  if ((op->op == WEIR_DEV_RECV || op->op == WEIR_DEV_SEND) && op->x == INT64_MAX) {
    ssize_t n = op->op == WEIR_DEV_RECV ? recv((int)op->fd, op->buf, (size_t)op->len, 0)
                                        : send((int)op->fd, op->buf, (size_t)op->len, MSG_NOSIGNAL);
    if (n >= 0) {
      *val = n;
      return 1;
    }
    /* A socket tells of a reset once, so what it said is the answer: another try would read an end. */
    if (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR && errno != ENOTSOCK) {
      *val = errno;
      return 0;
    }
  }
  if (op->op == WEIR_DEV_CLOSE) {
    *val = weir_dev_fs_close((int)op->fd, op->y != 0);
    return *val == 0;
  }
  int err = operand_err(op);
  if (err) {
    *val = err;
    return 0;
  }
  if (is_timer(op->op)) {
    struct timespec rem = ns_to_ts(op->x > 0 ? op->x : 0);
    while (rem.tv_sec > 0 || rem.tv_nsec > 0) {
      struct timespec next;
      if (nanosleep(&rem, &next) == 0) break;
      if (errno != EINTR) {
        *val = errno;
        return 0;
      }
      rem = next;
    }
    *val = 0;
    return 1;
  }
  if (op->op == WEIR_DEV_RESOLVE) return look_here(op, val);
  if (weir_dev_file_op(op->op)) return fs_run_here(op, val) == 1;
  return run_waits(op, val);
}

/* A wake descriptor (`wake_make`), never drained. */
int weir_dev_cancel_fd(void) { return wake_make(); }

/* Nothing drains a cancel descriptor, so it stays readable: every wait on it, past or future,
 * sees the request. */
void weir_dev_cancel_fd_signal(int fd) { wake_post(fd); }

void weir_dev_cancel_fd_close(int fd) { wake_close(fd); }

int weir_dev_run_in(const WeirDevOp *op, int64_t *val, int cancel_fd) {
  int err = operand_err(op);
  if (err) {
    *val = err;
    return 0;
  }
  struct pollfd p[2] = {{.fd = -1}, {.fd = cancel_fd, .events = POLLIN}};
  if (op->op == WEIR_DEV_TIMEOUT) {
    /* The delay is waited on the cancel descriptor alone, against the monotonic clock. */
    int64_t now = weir_dev_now(), delay = op->x > 0 ? op->x : 0;
    int r = poll_until(&p[1], 1, delay > INT64_MAX - now ? INT64_MAX : now + delay);
    *val = r < 0 ? errno : 0;
    return r > 0 ? -1 : r == 0;
  }
  Entry e;
  entry_of(&e, 0, op);
  e.fd = (int)op->fd;
  int64_t until = weir_dev_until(op->op, op->x, op->y);
  int last = until != INT64_MAX && weir_dev_now() >= until;
  int asked = 0;
  while (!last) {
    /* Tried before each wait, and once after a request: a completion the kernel has ready wins
     * over it, as on the simulated device. */
    int r = step(&e, val);
    if (r != 0) return r == 1;
    if (asked) {
      run_abandon(&e);
      return -1;
    }
    p[0] = (struct pollfd){.fd = e.fd, .events = (short)e.wait};
    p[1].revents = 0;
    r = poll_until(p, 2, until);
    if (r < 0) {
      *val = errno;
      run_abandon(&e);
      return 0;
    }
    asked = (p[1].revents & POLLIN) != 0;
    last = r == 0;
  }
  return step_last(&e, val) == 1;
}

/* One RECV of a child, whatever its deadline, which it would read. */
static __attribute__((noinline)) ssize_t child_try(const WeirDevOp *op) {
  WeirDevOp whole = *op;
  whole.x = INT64_MAX;
  return child_step(&whole);
}

int weir_dev_try(const WeirDevOp *op, int64_t *val) {
  int err = op->op == WEIR_DEV_RECV ? 0 : operand_err(op);
  if (err) {
    *val = err;
    return -1;
  }
  int fd = (int)op->fd;
  for (;;) {
    ssize_t n;
    switch (op->op) {
    case WEIR_DEV_RECV:
      n = recv(fd, op->buf, (size_t)op->len, MSG_DONTWAIT);
      if (n < 0 && errno == ENOTSOCK) n = child_try(op);
      break;
    case WEIR_DEV_SEND:
      n = send(fd, op->buf, (size_t)op->len, MSG_DONTWAIT | MSG_NOSIGNAL);
      if (n < 0 && errno == ENOTSOCK) n = child_step(op);
      break;
    case WEIR_DEV_ACCEPT:
      n = dev_accept(fd); /* every listener is non-blocking */
      break;
    case WEIR_DEV_SEND_TO:
      n = send_to(op);
      break;
    case WEIR_DEV_RECV_FROM:
      n = recv_from(op);
      break;
    default:
      *val = EINVAL;
      return -1;
    }
    if (n >= 0) {
      *val = n;
      return 1;
    }
    if (errno == EINTR) continue;
    if (errno == EAGAIN || errno == EWOULDBLOCK) return 0;
    *val = errno;
    return -1;
  }
}

const char *weir_dev_backend(void) {
  switch (backend()) {
  case BACKEND_URING:
    return "io_uring";
  case BACKEND_EPOLL:
    return "epoll";
  case BACKEND_KQUEUE:
    return "kqueue";
  default:
    return "none";
  }
}

/* A ring's ops bypass seccomp (research/confine.md §5): the filter denies io_uring, and the
 * backend is pinned to epoll before any worker starts. */
int weir_dev_pin_epoll(void) {
  if (!g_workers) return 1;
  if (g_backend == BACKEND_URING) return 0;
  g_backend = BACKEND_EPOLL;
  return 1;
}
#endif

#if !defined(WEIR_DEV_FILES)
/* ---- confinement: `weir build --confine` (docs/systems.md §26, docs/research/confine.md) ----
 * Reached only from `weir_rt_confine`, which C `main` calls only in a confined build, so an
 * unconfined binary's link drops all of it (decision 4900's section collection). */

/* `native::confine::Authority`'s bits. */
#define CONFINE_NET 1
#define CONFINE_FILES 2

#if defined(__linux__)
/* Landlock's ABI spelled here, so a host whose <linux/landlock.h> is older (or missing) still
 * compiles the runtime: the syscall numbers are one in every architecture's table, and the kernel
 * reads `size` bytes of the ruleset, refusing nonzero bytes past the fields its ABI knows. */
#define LL_CREATE 444
#define LL_ADD_RULE 445
#define LL_RESTRICT 446
#define LL_VERSION 1u
#define LL_RULE_PATH_BENEATH 1
#define LL_FS_EXECUTE 1ull
#define LL_NET_TCP 3ull /* BIND_TCP | CONNECT_TCP, ABI 4 */
#define LL_SCOPES 3ull  /* ABSTRACT_UNIX_SOCKET | SIGNAL, ABI 6 */
#define LL_RESTRICT_TSYNC (1u << 3)

typedef struct {
  uint64_t fs, net, scoped;
} LlRuleset;

typedef struct __attribute__((packed)) {
  uint64_t allowed;
  int32_t parent_fd;
} LlBeneath;

/* The file rights Landlock ABI `abi` handles: 13 at ABI 1, then REFER (2), TRUNCATE (3),
 * IOCTL_DEV (5), RESOLVE_UNIX (9). */
static uint64_t ll_fs_rights(long abi) {
  uint64_t r = (1ull << 13) - 1;
  if (abi >= 2) r |= 1ull << 13;
  if (abi >= 3) r |= 1ull << 14;
  if (abi >= 5) r |= 1ull << 15;
  if (abi >= 9) r |= 1ull << 16;
  return r;
}

static int ll_beneath(int ruleset, int dir, uint64_t rights) {
  LlBeneath b = {rights, dir};
  return syscall(LL_ADD_RULE, ruleset, LL_RULE_PATH_BENEATH, &b, 0) < 0 ? errno : 0;
}

/* The halt line `weir_dev_confine` answers. */
static char confine_why[256];

static const char *confine_fail(const char *what, int err) {
  snprintf(confine_why, sizeof confine_why, "--confine: %s (%s)", what, strerror(err));
  return confine_why;
}

#if defined(__x86_64__)
#define CONFINE_ARCH AUDIT_ARCH_X86_64
#elif defined(__aarch64__)
#define CONFINE_ARCH AUDIT_ARCH_AARCH64
#endif
#endif

#ifdef CONFINE_ARCH
/* The classes of system call the filter denies (research/confine.md §3), each by number where the
 * architecture has the call: a deny list keyed on authority, never an allow list of what libc
 * calls today. */
static const long SC_NET[] = {__NR_socket, __NR_socketpair, __NR_bind,   __NR_listen,
                              __NR_connect, __NR_accept,    __NR_accept4};
static const long SC_FILES[] = {
#ifdef __NR_open
    __NR_open,
#endif
#ifdef __NR_creat
    __NR_creat,
#endif
#ifdef __NR_mkdir
    __NR_mkdir,
#endif
#ifdef __NR_mknod
    __NR_mknod,
#endif
#ifdef __NR_unlink
    __NR_unlink,
#endif
#ifdef __NR_rmdir
    __NR_rmdir,
#endif
#ifdef __NR_rename
    __NR_rename,
#endif
#ifdef __NR_renameat
    __NR_renameat,
#endif
#ifdef __NR_link
    __NR_link,
#endif
#ifdef __NR_symlink
    __NR_symlink,
#endif
    __NR_openat,  __NR_openat2,  __NR_open_by_handle_at, __NR_mkdirat, __NR_mknodat,
    __NR_unlinkat, __NR_renameat2, __NR_linkat,          __NR_symlinkat, __NR_truncate,
};
/* Denied whatever the program holds: no root capability grants them. */
static const long SC_NEVER[] = {
#ifdef __NR_fork
    __NR_fork,
#endif
#ifdef __NR_vfork
    __NR_vfork,
#endif
#ifdef __NR_chmod
    __NR_chmod,
#endif
#ifdef __NR_chown
    __NR_chown,
#endif
#ifdef __NR_lchown
    __NR_lchown,
#endif
#ifdef __NR_utime
    __NR_utime,
#endif
#ifdef __NR_utimes
    __NR_utimes,
#endif
#ifdef __NR_futimesat
    __NR_futimesat,
#endif
#ifdef __NR_fchmodat2
    __NR_fchmodat2,
#endif
#ifdef __NR_mount_setattr
    __NR_mount_setattr,
#endif
#ifdef __NR_open_tree
    __NR_open_tree, __NR_move_mount, __NR_fsopen, __NR_fsconfig, __NR_fsmount, __NR_fspick,
#endif
    __NR_execve, __NR_execveat, __NR_ptrace, __NR_process_vm_readv, __NR_process_vm_writev,
    __NR_io_uring_setup, __NR_io_uring_enter, __NR_io_uring_register,
    __NR_fchmodat, __NR_fchownat, __NR_utimensat, __NR_setxattr, __NR_lsetxattr,
    __NR_removexattr, __NR_lremovexattr, __NR_chdir, __NR_chroot, __NR_mount, __NR_umount2,
    __NR_pivot_root,
};

#define SC_RET(v) BPF_STMT(BPF_RET | BPF_K, (v))
#define SC_ERRNO(e) SC_RET(SECCOMP_RET_ERRNO | ((e) & SECCOMP_RET_DATA))
/* The low 32 bits of the system call's first argument. */
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define SC_ARG0_LO offsetof(struct seccomp_data, args[0])
#else
#define SC_ARG0_LO (offsetof(struct seccomp_data, args[0]) + 4)
#endif

/* Appends `n` calls of `nrs`, each answered `EPERM`. */
static size_t sc_deny(struct sock_filter *f, size_t at, const long *nrs, size_t n) {
  for (size_t i = 0; i < n; i++) {
    f[at++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (uint32_t)nrs[i], 0, 1);
    f[at++] = (struct sock_filter)SC_ERRNO(EPERM);
  }
  return at;
}

/* Installs the filter on every thread (TSYNC); 0 or the errno. A call of another architecture's
 * table (x32's on x86_64) kills the process: its numbers mean other calls. `clone3` answers
 * ENOSYS, so libc falls back to `clone`, whose flags the filter can read: a thread
 * (`CLONE_THREAD`) is allowed, a process is not. */
static int sc_install(int64_t held) {
  struct sock_filter f[256];
  size_t n = 0;
  f[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch));
  f[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, CONFINE_ARCH, 1, 0);
  f[n++] = (struct sock_filter)SC_RET(SECCOMP_RET_KILL_PROCESS);
  f[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr));
#ifdef __x86_64__
  f[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, 0x40000000u, 0, 1);
  f[n++] = (struct sock_filter)SC_RET(SECCOMP_RET_KILL_PROCESS);
#endif
  if (!(held & CONFINE_NET)) n = sc_deny(f, n, SC_NET, sizeof SC_NET / sizeof *SC_NET);
  if (!(held & CONFINE_FILES)) n = sc_deny(f, n, SC_FILES, sizeof SC_FILES / sizeof *SC_FILES);
  n = sc_deny(f, n, SC_NEVER, sizeof SC_NEVER / sizeof *SC_NEVER);
  f[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_clone3, 0, 1);
  f[n++] = (struct sock_filter)SC_ERRNO(ENOSYS);
  f[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_clone, 0, 3);
  f[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, SC_ARG0_LO);
  f[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JSET | BPF_K, CLONE_THREAD, 1, 0);
  f[n++] = (struct sock_filter)SC_ERRNO(EPERM);
  f[n++] = (struct sock_filter)SC_RET(SECCOMP_RET_ALLOW);
  assert(n <= sizeof f / sizeof *f);
  struct sock_fprog prog = {(unsigned short)n, f};
  if (syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_TSYNC, &prog) != 0) {
    return errno ? errno : EAGAIN; /* a positive answer names a thread TSYNC could not reach */
  }
  return 0;
}
#endif

const char *weir_dev_confine(int64_t held) {
  confined = 1;
#if defined(__APPLE__)
  /* The driver refuses `--confine` for macOS too; this answers a binary built anyway. */
  (void)held;
  return "--confine: confinement is built on Linux's seccomp and Landlock, which macOS lacks";
#elif !defined(CONFINE_ARCH)
  (void)held;
  return "--confine: the runtime's seccomp filter is built for x86_64 and aarch64 only";
#else
  g_child_refused = 1;
  if (!weir_dev_pin_epoll()) {
    return "--confine: io_uring's operations bypass seccomp, so a confined binary runs on "
           "epoll; unset WEIR_DEVICE=uring";
  }
  int files = (held & CONFINE_FILES) != 0;
  long abi = syscall(LL_CREATE, NULL, 0, LL_VERSION);
  int ll_err = abi < 0 ? errno : 0;
  if (files && abi < 2) {
    if (abi < 0) {
      snprintf(confine_why, sizeof confine_why,
               "--confine: the program holds files, which needs Landlock ABI 2 (Linux 5.19); "
               "this kernel has no Landlock (%s)",
               strerror(ll_err));
    } else {
      snprintf(confine_why, sizeof confine_why,
               "--confine: the program holds files, which needs Landlock ABI 2 (Linux 5.19); "
               "this kernel's is ABI %ld",
               abi);
    }
    return confine_why;
  }
  if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
    return confine_fail("the kernel refused PR_SET_NO_NEW_PRIVS", errno);
  }
  if (abi >= 1) {
    LlRuleset rs = {ll_fs_rights(abi), abi >= 4 && !(held & CONFINE_NET) ? LL_NET_TCP : 0,
                    abi >= 6 ? LL_SCOPES : 0};
    int rfd = (int)syscall(LL_CREATE, &rs, sizeof rs, 0);
    if (rfd < 0) return confine_fail("Landlock refused the ruleset", errno);
    int err = 0;
    if (files) {
      /* Beneath the working directory, each preopen and the directory part of each path an
       * argument names, every right the ABI has but EXECUTE. */
      uint64_t allow = rs.fs & ~LL_FS_EXECUTE;
      int cwd = open(".", O_PATH | O_DIRECTORY | O_CLOEXEC);
      err = cwd < 0 ? errno : ll_beneath(rfd, cwd, allow);
      if (cwd >= 0) close(cwd);
      for (size_t i = 0; !err && i < g_npreopens; i++) err = ll_beneath(rfd, g_preopens[i].fd, allow);
      for (size_t i = 0; !err && g_args && g_args[i]; i++) {
        for (int value = 0; !err && value < 2; value++) {
          const char *p = arg_path(i, value);
          size_t n = p ? directory_part(p) : 0;
          int d = n ? open_directory(p, n, O_PATH) : -1;
          if (d < 0) continue; /* no path, or a directory PREOPEN answers its errno of */
          err = ll_beneath(rfd, d, allow);
          close(d);
        }
      }
    }
    if (!err) {
      /* Every thread at once where the ABI has TSYNC; else the main thread, before the runtime
       * has started any other, so each thread inherits the domain at its `clone`. */
      long r = syscall(LL_RESTRICT, rfd, LL_RESTRICT_TSYNC);
      if (r < 0 && errno == EINVAL) r = syscall(LL_RESTRICT, rfd, 0);
      err = r < 0 ? errno : 0;
    }
    close(rfd);
    if (err) return confine_fail("Landlock refused the working directory's rule or the domain", err);
  }
  int err = sc_install(held);
  if (err) return confine_fail("the kernel refused the seccomp filter (CONFIG_SECCOMP_FILTER)", err);
  return NULL;
#endif
}
#endif
