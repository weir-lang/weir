#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <signal.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/resource.h>
#if !defined(__APPLE__)
#include <malloc.h>
#include <stdio_ext.h>
#include <sys/auxv.h>
#include <sys/prctl.h>
#include <link.h>
#include <sys/syscall.h>
#include <sys/eventfd.h>
#endif
#if defined(__x86_64__) || defined(__i386__)
#include <cpuid.h>
#if defined(__APPLE__)
#include <sys/sysctl.h>
#endif
#endif

#include "rt_dev.h"

// A part of this file whose macro is defined is left out: a library written in Weir gives its
// symbols (selfhost/rt/, built by `weirc --library`). What that library reads of the rest has a C
// symbol then. The scheduler waits by the library's locks.
#if defined(WEIR_RT_SCHED) && !defined(WEIR_RT_LOCK)
#define WEIR_RT_LOCK
#endif
#if defined(WEIR_RT_HEAP) || defined(WEIR_RT_ARENA) || defined(WEIR_RT_LOCK) || defined(WEIR_RT_TRACE) || \
    defined(WEIR_RT_SIM) || defined(WEIR_RT_REPORT)
#define RT_SHARED
#define alloc_count rt_allocated
#define heap_live rt_live
#define alloc_count_path rt_tells_live
#define cur_thread rt_cur_thread
#define par_mode rt_par_mode
#define my_waiter rt_my_waiter
#define report rt_report
#define par_threads rt_par_threads
#define dev_real rt_dev_real
#define sim_children rt_sim_children
#define stress_drain_us rt_stress_drain_us
#define stress_threads rt_stress_threads
#define threads_refused rt_refused
#include <sys/syscall.h>
int64_t rt_futex_call(void) { return SYS_futex; }
#else
#define RT_SHARED static
#endif

#if defined(WEIR_RT_LOCK)
// The lock and the condition of selfhost/rt/lock.weir, a futex each, by pthread's names.
typedef struct {
    uint32_t held;
} RtLock;
typedef struct {
    uint32_t signals, waiting;
} RtCond;
void weir_rt_mutex_lock(RtLock *l);
uint8_t weir_rt_mutex_try(RtLock *l);
void weir_rt_mutex_unlock(RtLock *l);
void weir_rt_cond_wait(RtCond *c, RtLock *l);
uint8_t weir_rt_cond_until(RtCond *c, RtLock *l, int64_t until);
void weir_rt_cond_signal(RtCond *c, uint8_t all);
#undef PTHREAD_MUTEX_INITIALIZER
#undef PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP
#undef PTHREAD_COND_INITIALIZER
#define PTHREAD_MUTEX_INITIALIZER {0}
#define PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP {0}
#define PTHREAD_COND_INITIALIZER {0, 0}
#define pthread_mutex_t RtLock
#define pthread_cond_t RtCond
#define pthread_mutex_init(l, attr) ((void)(attr), (l)->held = 0)
#define pthread_mutex_destroy(l) ((void)(l))
#define pthread_mutex_lock(l) weir_rt_mutex_lock(l)
#define pthread_mutex_trylock(l) (weir_rt_mutex_try(l) ? 0 : EBUSY)
#define pthread_mutex_unlock(l) weir_rt_mutex_unlock(l)
#define pthread_cond_init(c, attr) (*(c) = (RtCond){0, 0})
#define pthread_cond_destroy(c) ((void)(c))
#define pthread_cond_wait(c, l) weir_rt_cond_wait(c, l)
#define pthread_cond_clockwait(c, l, clock, at) \
    (weir_rt_cond_until(c, l, (int64_t)(at)->tv_sec * 1000000000 + (at)->tv_nsec) ? 0 : ETIMEDOUT)
#define pthread_cond_signal(c) weir_rt_cond_signal(c, 0)
#define pthread_cond_broadcast(c) weir_rt_cond_signal(c, 1)
#endif

// An arena chunk's header, before its first allocation. `align_log` is log2 of the alignment the
// chunk was taken at: an arena's chunk alignment is its newest chunk's (16 with none), raised to
// a request's alignment past it (`weir_rt_arena_refill`; systems.md §7).
typedef struct WeirChunk {
    struct WeirChunk *next;
    uint64_t size : 56; /* total bytes, header included */
    uint64_t align_log : 8;
} WeirChunk;
_Static_assert(sizeof(WeirChunk) == 16, "chunk header layout");

// A region owner's backing `Alloc` (research/alloc-storage.md §2.4): `fn(env, NULL, size, align)`
// is its `alloc` of `Layout { size, align }`, `fn(env, p, size, align)` its `free` of block `p`
// (returning NULL). The root's is `weir_rt_root_backing`; a user handler's is a trampoline into
// its clauses with its frame as `env`; an arena's is `weir_rt_arena_backing`.
typedef void *(*WeirBacking)(void *env, void *p, uint64_t size, uint64_t align);

// A registered value's glue: `kind` names its type, which the destroy site's dispatcher maps to
// the glue it instantiated with the capabilities in scope there. `drop_fn` is always NULL; it
// keeps the node at 40 bytes, the interpreter's `TRACK_NODE` (src/interp/storage.rs).
typedef struct WeirDropNode {
    void (*drop_fn)(void *ptr, const void *caps);
    int64_t kind;
    void *ptr;
    int rc; /* an `Rc` payload: its glue is guarded by the cell header */
    struct WeirDropNode *next;
} WeirDropNode;

// A destroy site's glue: runs the glue of type `kind` on `ptr` with that site's `caps`.
typedef void (*WeirGlue)(int64_t kind, void *ptr, const void *caps);

// An arena owner is `ARENA_WORDS` words (src/layout.rs).
typedef struct WeirArena {
    uint8_t *cur;
    uint8_t *end;
    WeirChunk *chunks;
    WeirDropNode *drops; /* bumped in the arena itself */
    WeirBacking backing;
    void *env;
} WeirArena;
_Static_assert(sizeof(WeirArena) == 48, "arena layout");

// An `Rc` cell is this header, then its payload. `count` is the live handles; `glue_done`
// records that the payload's glue has run (at count zero, or by its region's release).
typedef struct WeirRcHdr {
    int64_t count;
    int64_t glue_done;
} WeirRcHdr;

// A pool slot (`POOL_SLOT_BYTES` in src/interp/storage.rs). `generation`, `quarantined` and
// `ptr` are read by the inlined handle check. A live node's `size`/`align` are its layout, for
// the `free` that gives it back; `kind` its registered glue (0: none). Registered slots form a
// list, newest first, through `older`/`newer` (index + 1, 0: none), so a release runs glue in
// reverse registration order; a free slot's `older` links the free list.
typedef struct WeirPoolSlot {
    uint32_t generation;
    uint32_t quarantined;
    void *ptr;
    uint64_t size;
    uint32_t align;
    uint32_t kind;
    uint32_t older;
    uint32_t newer;
} WeirPoolSlot;
_Static_assert(sizeof(WeirPoolSlot) == 40, "pool slot layout");

// A pool owner is `POOL_WORDS` words (src/layout.rs).
typedef struct WeirPool {
    WeirPoolSlot *slots;
    uint32_t len;
    uint32_t cap;
    uint32_t free_head;  /* slot index + 1, 0: none */
    uint32_t newest;     /* newest registered slot index + 1, 0: none */
    WeirBacking backing;
    void *env;
} WeirPool;
_Static_assert(sizeof(WeirPool) == 40, "pool layout");

// Text by address and length: a `Str` may hold a NUL.
typedef struct {
    const char *p;
    size_t n;
} Text;

// A `Str`: its length is the word before its bytes (`intern_str` in llvm.rs).
static Text str_text(const char *s) {
    int64_t n;
    memcpy(&n, s - sizeof n, sizeof n);
    return (Text){ s, (size_t)n };
}

static Text c_text(const char *s) { return (Text){ s, strlen(s) }; }

static Text *trace_buf = NULL;
static size_t trace_len = 0;
static size_t trace_cap = 0;

#if !defined(WEIR_RT_REPORT)
// The `--coins` path: the increasing indices of its `true` answers. Answer `coins_pos` is `true`
// when it is `coins_true[coins_next]`; every other answer is `false`.
static uint32_t *coins_true = NULL;
static size_t coins_n = 0, coins_cap = 0, coins_next = 0;
static uint64_t coins_pos = 0;
#endif

// Successful program allocations, kept under `--alloc-count-file` only: a word that every thread
// wrote at each took a fifth of the CPU of a compiler on 16. Trace and coin buffers are harness
// state and not counted.
RT_SHARED _Atomic uint64_t alloc_count = 0;
// Root-heap blocks allocated and not yet freed (`weir_rt_heap_alloc` less `weir_rt_heap_free`),
// kept under `--alloc-count-file` only: the differential checks frees with it.
RT_SHARED _Atomic int64_t heap_live = 0;
RT_SHARED const char *alloc_count_path = NULL;

__attribute__((always_inline)) static inline void note_alloc(void) {
    if (__builtin_expect(alloc_count_path != NULL, 0)) alloc_count++;
}
#if !defined(WEIR_RT_REPORT)
// `--alloc-count-file`'s file when a confined binary opened it before main (`weir_rt_confine`).
static FILE *alloc_count_file = NULL;
#endif

#if defined(WEIR_RT_SCHED)
// The lock, the waits and the threads of selfhost/rt/sched.weir.
void weir_rt_enter(void);
void weir_rt_leave(void);
uint8_t weir_rt_enter_now(void);
void weir_rt_end(void);
void rt_enter(void) { weir_rt_enter(); }
void rt_leave(void) { weir_rt_leave(); }
#define rt_exit_begin weir_rt_end
#define par_threads rt_par_threads
#define dev_real rt_dev_real
#define sim_children rt_sim_children
int par_threads = 1;
_Thread_local int par_mode = 0;
int dev_real = 0;
int sim_children = 0;
_Thread_local void *my_waiter = NULL;
#define RT_SPIN_MUTEX_INITIALIZER PTHREAD_MUTEX_INITIALIZER
#else
// One lock over the runtime state threads share (`par` branches run on OS threads): the waiter
// registry, the trace, the simulated device and in-flight lists, table and shard bookkeeping.
// Re-entrant per thread through `rt_depth`, since drop callbacks re-enter the runtime. What
// independent threads touch on every operation stays off it: a `Mutex`'s word, a slot's state
// (`slot_new`, `slot_take`, `slot_park`, `slot_wake`, a real `slot_submit`), the shards' queues,
// a worker-less `sys_run` and `sys_try` (decisions 601, 626), and the idle path of a thread that
// owns a device worker: its nap in `slot_next` and its pump's completions, under its worker's
// `lock` (decision 1240).
// A lock a short critical section holds, which a waiter may take ahead of an older one: glibc's
// adaptive mutex spins before it sleeps; Darwin's first-fit mutex lets a running thread barge in
// rather than handing the lock to the oldest waiter, which costs a context switch a release.
#if defined(__APPLE__) && defined(PTHREAD_FIRSTFIT_MUTEX_INITIALIZER)
#define RT_SPIN_MUTEX_INITIALIZER PTHREAD_FIRSTFIT_MUTEX_INITIALIZER
#elif defined(__APPLE__)
#define RT_SPIN_MUTEX_INITIALIZER PTHREAD_MUTEX_INITIALIZER
#else
#define RT_SPIN_MUTEX_INITIALIZER PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP
#endif
static pthread_mutex_t rt_lock = RT_SPIN_MUTEX_INITIALIZER;
static pthread_cond_t rt_cond = PTHREAD_COND_INITIALIZER;
static _Thread_local int rt_depth = 0;
// Set by the thread that prints the outcome and exits: no other thread enters after it.
static int exiting = 0;

RT_SHARED void rt_enter(void) {
    if (rt_depth++ > 0) return;
    pthread_mutex_lock(&rt_lock);
    while (exiting) pthread_cond_wait(&rt_cond, &rt_lock);
}

RT_SHARED void rt_leave(void) {
    if (--rt_depth == 0) pthread_mutex_unlock(&rt_lock);
}
#endif

#if defined(WEIR_RT_REPORT)
#if !defined(WEIR_RT_TRACE)
#error "selfhost/rt/report.weir is linked with selfhost/rt/trace.weir"
#endif
// selfhost/rt/report.weir's: the streams, how a run ends, the coins, the stack guard.
void weir_rt_out_flush(void);
void weir_rt_out_flush_waiting(void);
void weir_rt_stream_out(const char *p, size_t n);
void weir_rt_stream_err(const char *p, size_t n);
__attribute__((noreturn)) void weir_rt_halt_by(const char *s, size_t n);
__attribute__((noreturn)) void weir_rt_inconclusive(const char *s, size_t n);
uint8_t weir_rt_coin_next(void);
void weir_rt_guard_thread(void *alt, void *lo);
void weir_rt_guard_move(uintptr_t lo, uintptr_t hi, uintptr_t was[2]);
void weir_rt_tell_refused(int32_t e, int64_t started, int64_t asked);
#define out_flush_locked weir_rt_out_flush
#define out_flush weir_rt_out_flush_waiting
#define coin_answer weir_rt_coin_next
#define stack_guard_arm weir_rt_guard_thread
#define stack_guard_move weir_rt_guard_move
#define exit_inconclusive(s) weir_rt_inconclusive(s, strlen(s))
__attribute__((noreturn)) void rt_halt(const char *s) { weir_rt_halt_by(s, strlen(s)); }
#else
// Whether stdout holds bytes of the root `Stdout` that no flush has written yet; written under
// the lock.
static int out_dirty = 0;

// The errno of the first write of the root `Stdout` (`out_failed`) and `Stderr` (`err_failed`)
// that failed since the last `try_write` answered, 0 for none; under the lock (decision 14690).
// While one is kept, the stream's `write` and `write_bytes` write nothing: the bytes are lost.
static int out_failed = 0, err_failed = 0;

// Whether the process started with SIGPIPE ignored (`trap '' PIPE`, a supervisor), read once by
// `weir_rt_init` (decision 14697). A pipe nobody reads is then an ordinary failure of the stream,
// kept as any other is, as C tools meet `EPIPE` and Go's runtime does when it finds the signal
// ignored at start.
static int sigpipe_ignored = 0;

// Whether a kept failure `e` ends the process by SIGPIPE.
static int pipe_fatal(int e) {
#if defined(WEIR_RT_LIBRARY)
    // SIGPIPE is the host's here: where it ends the process it has.
    (void)e;
    return 0;
#else
    return e == EPIPE && !sigpipe_ignored;
#endif
}

// Ends the process as a C program whose stdout or stderr is a pipe nobody reads ends: by SIGPIPE,
// its default action given back (the runtime ignores it, so that a device's pipe or socket
// answers `EPIPE`, decision 556), called only when `pipe_fatal`. Nothing is flushed and no lock
// is taken after the decision: another thread may hold either (halt_now's discipline).
__attribute__((noreturn)) static void die_by_sigpipe(void) {
    weir_dev_children_end();
    signal(SIGPIPE, SIG_DFL);
    sigset_t set;
    sigemptyset(&set);
    sigaddset(&set, SIGPIPE);
    pthread_sigmask(SIG_UNBLOCK, &set, NULL);
    raise(SIGPIPE);
    _exit(128 + SIGPIPE);
}

// Under the lock, after a stdio call on `f` that set `errno` as `e` and failed if `bad`: a failure
// is kept in `*failed` unless one is, and what stdio still holds of `f` is dropped, so it is not
// written after bytes written later. A pipe nobody reads ends the process when `fatal`. In a
// library the stream is the host's, and so are its mark of an error and what it holds.
static void stream_check(FILE *f, int bad, int *failed, int e, int fatal) {
#if defined(WEIR_RT_LIBRARY)
    if (bad && !*failed) *failed = e ? e : EIO;
    (void)f, (void)fatal;
    return;
#endif
    (void)bad;
    if (!ferror(f)) return;
    if (!*failed) *failed = e ? e : EIO;
    clearerr(f);
#if defined(__APPLE__)
    fpurge(f);
#else
    __fpurge(f);
#endif
    if (fatal && pipe_fatal(*failed)) die_by_sigpipe();
}

// Under the runtime lock: writes what the root `Stdout` buffered. A failure is kept for the
// next write or `try_write`, which a closed pipe ends.
static void out_flush_locked(void) {
    if (!__atomic_load_n(&out_dirty, __ATOMIC_RELAXED)) return;
    __atomic_store_n(&out_dirty, 0, __ATOMIC_RELAXED);
    int saved = errno;
    errno = 0;
    int bad = fflush(stdout) != 0;
    stream_check(stdout, bad, &out_failed, errno, 0);
    errno = saved;
}

// Under the lock: the `n` bytes at `p` to `f` by an infallible op of the root `Stdout` or
// `Stderr`, whose kept failure is `*failed`: nothing while one is kept, and a pipe nobody reads,
// met now or before, ends the process.
static void stream_put(FILE *f, int *failed, const void *p, size_t n) {
    if (pipe_fatal(*failed)) die_by_sigpipe();
#if defined(WEIR_RT_LIBRARY)
    // The host may mend its stream, and hears of no kept failure as an executable's end tells one.
    if (n == 0) return;
#else
    if (*failed || n == 0) return;
#endif
    errno = 0;
    int bad = fwrite(p, 1, n, f) < n;
    stream_check(f, bad, failed, errno, 1);
}

// `out_flush_locked` for a thread without the lock. Every thread flushes before it waits for
// anything outside itself (the device, another thread, the clock, standard input), so what a
// program printed is seen before it sleeps however stdout is buffered, while a loop that only
// computes and prints keeps the buffer's batching (decision 4817). Nothing buffered costs one
// load: the thread that printed set the flag itself, so it reads it set.
static void out_flush(void) {
    if (!__atomic_load_n(&out_dirty, __ATOMIC_RELAXED)) return;
    rt_enter();
    out_flush_locked();
    rt_leave();
}
#endif

#if !defined(WEIR_RT_SCHED)
// Waits on `c` with the lock held once or more; the depth is restored after.
static void rt_wait_on(pthread_cond_t *c) {
    out_flush_locked();
    int d = rt_depth;
    rt_depth = 0;
    pthread_cond_wait(c, &rt_lock);
    rt_depth = d;
    while (exiting) pthread_cond_wait(&rt_cond, &rt_lock);
}

// `rt_wait_on` until `at` on the monotonic clock at the latest: 0 once `at` has passed.
static int rt_wait_until(pthread_cond_t *c, const struct timespec *at) {
    out_flush_locked();
    int d = rt_depth;
    rt_depth = 0;
#if defined(__APPLE__)
    // Darwin has no clock-selecting wait: the deadline less `weir_dev_now`'s reading (the same
    // clock, CLOCK_MONOTONIC), waited for relative to now; one already passed waits for nothing.
    int64_t left = ((int64_t)at->tv_sec * 1000000000 + at->tv_nsec) - weir_dev_now();
    int r = ETIMEDOUT;
    if (left > 0) {
        struct timespec rel = {(time_t)(left / 1000000000), (long)(left % 1000000000)};
        r = pthread_cond_timedwait_relative_np(c, &rt_lock, &rel);
    }
#else
    int r = pthread_cond_clockwait(c, &rt_lock, CLOCK_MONOTONIC, at);
#endif
    rt_depth = d;
    while (exiting) pthread_cond_wait(&rt_cond, &rt_lock);
    return r != ETIMEDOUT;
}

// What a blocked thread waits for: a ready continuation, a free lock word, the end of a `par`'s
// branches, an in-flight op's completion, the end of a `sys_run_in` on this thread's worker, a
// `sys_run` or `sys_run_in` op's turn on the simulated device (`WeirSleep`).
typedef enum { WAIT_NEXT, WAIT_LOCK, WAIT_JOIN, WAIT_REAP, WAIT_RUN_IN, WAIT_SIM } WeirWait;
// A `Mutex` lock word's bit set while a thread may be parked on it (`weir_rt_lock_acquire`).
enum { LOCK_PARKED = 1 };

// A thread blocked in `block_on`, and what it waits for, so a deadlock check re-reads each
// condition. `worker` is the thread's device worker, or -1: a thread with one blocks in the
// kernel, so a wake writes that worker's eventfd (decision 390); one without waits on its own
// `cond`, so a wake reaches it alone. `choice`: what a `WAIT_NEXT` or `WAIT_REAP` waiter was chosen
// for (`choice_of`), 0 for one not chosen.
// A waiter a wake looks for is also on a side list (`snext`, `sprev`), so a wake finds it without
// scanning every waiter (decision 626): a `WAIT_NEXT` waiter not yet chosen on its
// table's `sleeping` list, a `WAIT_LOCK` waiter on its word's bucket (`lock_bucket`). A thread
// napping in `slot_next` (`next_nap`, decision 1240) is in neither: its table's `napping` bitmap
// lists it.
typedef struct WeirWaiter {
    WeirWait kind;
    void *p;
    int64_t need;
    struct WeirWaiter *next;
    struct WeirWaiter **pprev; // the link that points here: unlinked in O(1)
    int worker;
    struct WeirWaiter *snext; // selfhost/rt/lock.weir reads the fields up to here
    struct WeirWaiter **sprev; // null while off the list
    uint64_t choice; // atomic
    pthread_cond_t cond;
} WeirWaiter;

static WeirWaiter *waiters = NULL;

// Threads parked on `Mutex` words, hashed by the word's address. Under the runtime lock.
#if defined(WEIR_RT_LOCK)
WeirWaiter **weir_rt_lock_bucket(const void *word);
#define lock_bucket weir_rt_lock_bucket
#else
enum { LOCK_BUCKETS = 64 };
static WeirWaiter *lock_parked[LOCK_BUCKETS];

static inline WeirWaiter **lock_bucket(const void *word) {
    uintptr_t a = (uintptr_t)word;
    return &lock_parked[((a >> 3) ^ (a >> 9)) % LOCK_BUCKETS];
}
#endif

// Under the runtime lock: puts `w` at the head of the side list `head`.
static void side_link(WeirWaiter **head, WeirWaiter *w) {
    w->snext = *head;
    w->sprev = head;
    if (*head) (*head)->sprev = &w->snext;
    *head = w;
}

// Under the runtime lock: takes `w` off its side list, if it is on one.
static void side_unlink(WeirWaiter *w) {
    if (!w->sprev) return;
    *w->sprev = w->snext;
    if (w->snext) w->snext->sprev = w->sprev;
    w->sprev = NULL;
}

// This thread's waiter while it is in `block_on`.
RT_SHARED _Thread_local WeirWaiter *my_waiter = NULL;
// Threads in `par_sequential`'s unregistered wait on `rt_cond`, which every wake broadcasts to.
// Atomic, changed under the runtime lock: a nap's batch reads it to decide whether to wake.
static int64_t seq_waiting = 0;
// The device worker this thread owns, or -1 (`dev_*` below). Read by `rt_wake` before its definition.
static _Thread_local int dev_w = -1;
static int waiter_ready(const WeirWaiter *w);
struct WeirSlotsRt;
static int listed_lands(struct WeirSlotsRt *rt);
static WeirWaiter *sleep_fire(int late);
static int timer_fire(int64_t wake);
static int64_t sleep_next(void);

static void waiter_wake(WeirWaiter *w) {
    if (w->worker >= 0) {
        if (w->worker != dev_w) weir_dev_wake(w->worker);
    } else {
        pthread_cond_signal(&w->cond);
    }
}

// The lock is kept to the process's end, so only this thread prints.
static void rt_exit_begin(void) {
#if !defined(WEIR_RT_LIBRARY)
    rt_enter();
    exiting = 1;
#endif
}

#if defined(WEIR_RT_REPORT)
void weir_rt_end(void) { rt_exit_begin(); }
// Takes the lock unless another thread has it.
uint8_t weir_rt_enter_now(void) {
    if (rt_depth == 0 && pthread_mutex_trylock(&rt_lock) != 0) return 0;
    rt_depth++;
    return 1;
}
#endif

// 0 under `--sequential-par`: a threadable `par` runs its branches on serialised threads (the run
// token below), any other on the calling thread.
RT_SHARED int par_threads = 1;
// This thread runs a branch of a threaded or serialised `par`: `slot_next` blocks instead of
// answering `NEXT_WAIT`.
RT_SHARED _Thread_local int par_mode = 0;
// This thread was started for a branch: it reaches shared-driven frames through `weir_rt_comm`.
static _Thread_local int par_spawned = 0;
// On the simulator's machine, the CPUs this thread is not to run on, a bit for each.
static _Thread_local uint8_t sim_kept_off = 0;
// Threads inside threaded `par`s (branch 0 included) and the ones blocked in `block_on`.
static int64_t live_threads = 0;
// The branches that have not begun, as the system refused them a thread (`par_go_without`). Added to
// under the runtime lock, and taken from with none by the thread that is about to run one.
static int64_t par_missing = 0;

// Serialised `par` (`--sequential-par`, decision 2540): the threads of threadable `par`s run one at
// a time, the one holding the run token. The holder runs until it would wait (`block_on` with its
// condition unmet, a real device's kernel call) or its branch ends, then hands the token to the
// last runnable thread in creation order, as the interpreter's `reschedule` does with no
// `Schedule` choice; nothing preempts it, as `yield_point` does not without a `Preempt` choice.
// A thread is runnable when it waits for the token alone (`w` null: not started, or back from a
// kernel call) or its `block_on` condition holds. On the simulator a hand-over that finds none is
// the interpreter's deadlock; on a real device the token is left free for the first thread a
// completion lets go on. Every field and the list are under the runtime lock.
typedef struct WeirSerial {
    struct WeirSerial *next;
    struct WeirSerial **pprev;
    WeirWaiter *w; // its waiter while in `block_on`
    int kernel;    // in a kernel call, the token released
    // It began, or its branch begins at a `slot_next`: only then is it given way to (`serial_beside`)
    int asks;
    pthread_cond_t cond;
} WeirSerial;

static WeirSerial *serial_head = NULL;
static WeirSerial **serial_tail = &serial_head;
static WeirSerial *serial_token = NULL;
static _Thread_local WeirSerial *serial_me = NULL;

// Under the runtime lock: appends `s` to the threads in creation order.
static void serial_link(WeirSerial *s) {
    *s = (WeirSerial){.pprev = serial_tail, .asks = 1};
    pthread_cond_init(&s->cond, NULL);
    *serial_tail = s;
    serial_tail = &s->next;
}

static void serial_unlink(WeirSerial *s) {
    *s->pprev = s->next;
    if (s->next) s->next->pprev = s->pprev;
    else serial_tail = s->pprev;
    pthread_cond_destroy(&s->cond);
}

__attribute__((noreturn)) void weir_rt_deadlock(void);
// The real backend runs (`weir_rt_init`); defined with the device state below.
RT_SHARED int dev_real;

// The last runnable serialised thread other than this one, or null.
static WeirSerial *serial_runnable(void) {
    WeirSerial *pick = NULL;
    for (WeirSerial *s = serial_head; s; s = s->next) {
        if (s != serial_me && !s->kernel && (!s->w || waiter_ready(s->w))) pick = s;
    }
    return pick;
}

// Under the runtime lock: the token to `pick`, which is woken, or free when null.
static void serial_hand(WeirSerial *pick) {
    serial_token = pick;
    if (!pick) return;
    if (pick->w) {
        waiter_wake(pick->w);
    } else {
        pthread_cond_signal(&pick->cond);
    }
}

// Under the runtime lock, by the holder: the token to the last runnable thread other than this
// one, or (real device) free when none is. On the simulator, with none runnable, a timer in flight
// due before every sleep completes (`timer_fire`), which may ready one, the holder's own wait
// included; else the earliest sleeper is due (`sleep_fire`) and takes it, the holder keeping it
// when that sleeper is its own.
static void serial_pass(void) {
    WeirSerial *pick = serial_runnable();
    int late = 0;
    while (!pick && !dev_real && timer_fire(sleep_next())) {
        late = 1;
        pick = serial_runnable();
        if (!pick && serial_me->w && waiter_ready(serial_me->w)) return;
    }
    if (!pick && !dev_real) {
        WeirWaiter *due = sleep_fire(late);
        if (!due) weir_rt_deadlock();
        if (due == my_waiter) return;
        for (WeirSerial *s = serial_head; s; s = s->next) {
            if (s->w == due) pick = s;
        }
    }
    serial_hand(pick);
}

// Under the runtime lock: waits until this thread holds the token, taking it if it is free.
static void serial_take(void) {
    while (serial_token != serial_me) {
        if (!serial_token) {
            serial_token = serial_me;
            break;
        }
        rt_wait_on(&serial_me->cond);
    }
    serial_me->asks = 1;
}

// Around a kernel call that may wait on a sibling (a real device): the token released, then taken
// back.
static void serial_kernel_enter(void) {
    serial_me->kernel = 1;
    if (serial_token == serial_me) serial_pass();
}

static void serial_kernel_leave(void) {
    serial_me->kernel = 0;
    serial_take();
}

// Wakes each waiter whose condition now holds. The caller's own waiter is skipped, since it
// re-checks its own condition. While a serialised thread holds the run token none is woken: each
// waits for the token too, and the hand-over wakes the one it picks.
static void rt_wake(void) {
    if (par_threads || !serial_token) {
        for (WeirWaiter *w = waiters; w; w = w->next) {
            if (w != my_waiter && waiter_ready(w)) waiter_wake(w);
        }
    }
    if (__atomic_load_n(&seq_waiting, __ATOMIC_SEQ_CST)) pthread_cond_broadcast(&rt_cond);
}
#endif

#if defined(WEIR_RT_TRACE)
void weir_rt_trace_note(const char *kind, size_t k, const char *p, size_t n);
size_t weir_rt_trace_text(char *to, const unsigned char *p, size_t n);
void weir_rt_trace_print(void);
#define push_fmt(kind, msg) weir_rt_trace_note(kind, strlen(kind), (msg).p, (msg).n)
#define trace_text weir_rt_trace_text
#define print_trace weir_rt_trace_print
#else
static void push_trace(Text s) {
    if (trace_len == trace_cap) {
        size_t ncap = trace_cap ? trace_cap * 2 : 16;
        Text *nbuf = (Text *)realloc(trace_buf, ncap * sizeof(Text));
        if (!nbuf) abort();
        trace_buf = nbuf;
        trace_cap = ncap;
    }
    trace_buf[trace_len++] = s;
}

static void push_fmt(const char *prefix, Text msg) {
    size_t plen = strlen(prefix);
    char *s = (char *)malloc(plen + msg.n);
    if (!s) abort();
    memcpy(s, prefix, plen);
    memcpy(s + plen, msg.p, msg.n);
    push_trace((Text){ s, plen + msg.n });
}
#endif

// Whether the binary prints the outcome report (`--report`, decision 4210): the program's
// `Stdout`, then its `outcome:` and `trace:` lines, as `weir run` prints them, with the root
// `Stderr` recorded in the trace. Without it the binary is a plain program: stdout carries only
// what the program writes to `Stdout`, the root `Stderr` writes to fd 2, events go nowhere, and
// the outcome is the exit status (a halt or an unwind also names itself on stderr).
RT_SHARED int report = 0;

// The exit status of each outcome (decision 4211), with or without `--report`: `exit <code>` its
// code, a value 0, a halt or an unwind 9 (as `weir run`, `weir explore` and `weir test` exit), a
// run the machine ended (a deadlock, a memory or threads limit) 4.
#define STATUS_FAILED 9
#define STATUS_INCONCLUSIVE 4

#if defined(WEIR_RT_REPORT)
void rt_stream_out(const char *p, size_t n) { weir_rt_stream_out(p, n); }
void rt_stream_err(const char *p, size_t n) { weir_rt_stream_err(p, n); }
#elif defined(WEIR_RT_TRACE)
void rt_stream_out(const char *p, size_t n) { fwrite(p, 1, n, stdout); }
void rt_stream_err(const char *p, size_t n) {
    out_flush_locked();
    stream_put(stderr, &err_failed, p, n);
}
void weir_rt_stderr_bytes(const char *b, int64_t n);
#else

void weir_rt_event(const char *s) {
    if (!report) return;
    rt_enter();
    push_trace(str_text(s));
    rt_leave();
}

void weir_rt_signal(const char *s) {
    if (!report) return;
    rt_enter();
    push_fmt("signal:", str_text(s));
    rt_leave();
}

// The root `Stderr.write(s)`: to fd 2 after what the root `Stdout` buffered, so a file or a
// terminal both go to holds them in the order written (decision 16219), or with `--report` a `stderr:` event of `s` without its
// final `\n`, which the trace's separator stands for (decision 4212), as the interpreter's.
void weir_rt_stderr(const char *s) {
    Text t = str_text(s);
    rt_enter();
    if (report) {
        if (t.n > 0 && t.p[t.n - 1] == '\n') t.n--;
        push_fmt("stderr:", t);
    } else {
        out_flush_locked();
        stream_put(stderr, &err_failed, t.p, t.n);
    }
    rt_leave();
}

// The length of the well-formed UTF-8 sequence at `p[0..n)` (Unicode Table 3-7), 0 when there is
// none there; a NUL counts as none, as in the interpreter's `trace_text`.
static size_t utf8_seq(const unsigned char *p, size_t n) {
    unsigned char c = p[0];
    if (c >= 0x01 && c <= 0x7F) return 1;
    size_t k = c >= 0xC2 && c <= 0xDF ? 2 : c >= 0xE0 && c <= 0xEF ? 3 : c >= 0xF0 && c <= 0xF4 ? 4 : 0;
    if (k == 0 || k > n) return 0;
    unsigned char lo = 0x80, hi = 0xBF;
    if (c == 0xE0) lo = 0xA0;
    if (c == 0xED) hi = 0x9F;
    if (c == 0xF0) lo = 0x90;
    if (c == 0xF4) hi = 0x8F;
    if (p[1] < lo || p[1] > hi) return 0;
    for (size_t i = 2; i < k; i++) {
        if (p[i] < 0x80 || p[i] > 0xBF) return 0;
    }
    return k;
}

// Writes the `len` bytes at `p` into `s` as trace text (the interpreter's `trace_text`): each
// one outside well-formed UTF-8, and each NUL, as U+FFFD; `s` holds `3 * len` bytes. The count
// written.
static size_t trace_text(char *s, const unsigned char *p, size_t len) {
    size_t o = 0;
    for (size_t i = 0; i < len;) {
        size_t k = utf8_seq(p + i, len - i);
        if (k) {
            memcpy(s + o, p + i, k);
            o += k;
            i += k;
        } else {
            memcpy(s + o, "\xEF\xBF\xBD", 3);
            o += 3;
            i++;
        }
    }
    return o;
}

// The root `Stderr.write_bytes(b)` (decision 4185): `b`'s bytes to fd 2, or with `--report` a
// `stderr:` event of them, each one outside well-formed UTF-8, and each NUL, as U+FFFD, as the
// interpreter's `trace_text`, and a final `\n` left out (decision 4212). Rust's
// `Utf8Error::error_len` replaces a maximal invalid subpart with one U+FFFD per byte too.
void weir_rt_stderr_bytes(const char *b, int64_t n) {
    rt_enter();
    const unsigned char *p = (const unsigned char *)b;
    size_t len = n > 0 ? (size_t)n : 0;
    if (!report) {
        out_flush_locked();
        stream_put(stderr, &err_failed, p, len);
        rt_leave();
        return;
    }
    char *s = (char *)malloc(7 + 3 * len);
    if (!s) abort();
    memcpy(s, "stderr:", 7);
    size_t o = 7 + trace_text(s + 7, p, len);
    if (o > 7 && s[o - 1] == '\n') o--;
    push_trace((Text){ s, o });
    rt_leave();
}

// `event(b)` of a byte view (decision 4509): with `--report`, an event of `b`'s bytes as
// `trace_text` writes them.
void weir_rt_event_bytes(const char *b, int64_t n) {
    if (!report) return;
    size_t len = n > 0 ? (size_t)n : 0;
    char *s = (char *)malloc(3 * len + 1);
    if (!s) abort();
    Text t = { s, trace_text(s, (const unsigned char *)b, len) };
    rt_enter();
    push_trace(t);
    rt_leave();
}
#endif

#if !defined(WEIR_RT_REPORT)
// The last byte the root `Stdout` wrote, -1 before the first.
static int out_last = -1;

// The root `Stdout`'s `write` and `write_bytes` (decision 4030): the bytes go to stdout, ahead
// of the outcome; a failure is kept for `try_write`, and a closed pipe ends the process.
void weir_rt_stdout(const char *p, int64_t n) {
    rt_enter();
    if (n > 0) {
        out_last = (unsigned char)p[n - 1];
        __atomic_store_n(&out_dirty, 1, __ATOMIC_RELAXED);
    }
    stream_put(stdout, &out_failed, p, n > 0 ? (size_t)n : 0);
    rt_leave();
}

// Before the outcome line: ends a last line of output the program left open, as the
// interpreter's `write_stdout` does.
static void out_sep(void) {
    if (out_last >= 0 && out_last != '\n') fputc('\n', stdout);
}

// How many branches the system refused a thread so far (`par_go_without`).
RT_SHARED int64_t threads_refused = 0;

#if !defined(WEIR_RT_TRACE)
static void print_trace(void) {
    fputs("trace: ", stdout);
    for (size_t i = 0; i < trace_len; i++) {
        if (i > 0) fputs(", ", stdout);
        fwrite(trace_buf[i].p, 1, trace_buf[i].n, stdout);
    }
    fputc('\n', stdout);
    int64_t missed = __atomic_load_n(&threads_refused, __ATOMIC_SEQ_CST);
    if (missed) fprintf(stdout, "threads refused: %lld\n", (long long)missed);
}
#endif

// The escape of byte `c` in a quoted message, written to `e` (6 bytes): `"` and `\` escaped,
// `\0`, `\n`, `\r`, `\t`, any other control as `\u{<hex>}`, the rest as it is; its length.
// Async-signal-safe: `halt_now` uses it.
static size_t quote_byte(char *e, unsigned char c) {
    static const char hex[] = "0123456789abcdef";
    switch (c) {
    case '"':
    case '\\':
        e[0] = '\\';
        e[1] = (char)c;
        return 2;
    case 0:
        memcpy(e, "\\0", 2);
        return 2;
    case '\n':
        memcpy(e, "\\n", 2);
        return 2;
    case '\r':
        memcpy(e, "\\r", 2);
        return 2;
    case '\t':
        memcpy(e, "\\t", 2);
        return 2;
    }
    if (c >= 0x20 && c != 0x7f) {
        e[0] = (char)c;
        return 1;
    }
    memcpy(e, "\\u{", 3);
    size_t n = 3;
    if (c >= 0x10) e[n++] = hex[c >> 4];
    e[n++] = hex[c & 15];
    e[n++] = '}';
    return n;
}

static void print_quoted(FILE *to, Text s) {
    char e[6];
    fputc('"', to);
    for (size_t i = 0; i < s.n; i++) fwrite(e, 1, quote_byte(e, (unsigned char)s.p[i]), to);
    fputc('"', to);
}

// The most bytes of the line `halt_now` writes, a cut message's `…` and closing quote included.
#define HALT_LINE_MAX 1024

// Ends the process as a halt: the line `halt "<s>"` on fd 2 in one `write(2)`, then `_exit(9)`,
// so no lock, no stdio and no `atexit` handler (decision 5720). Async-signal-safe (`on_fault`
// ends here). The first thread to finish its line writes it, and one finishing meanwhile pauses
// until that thread's `_exit`; the line is made before that test, so a thread whose halt
// overflows its stack while making it ends in `on_fault` instead of pausing.
__attribute__((noreturn)) static void halt_now(Text s) {
    static char halting = 0;
    char line[HALT_LINE_MAX];
    memcpy(line, "halt \"", 6);
    size_t o = 6;
    for (size_t i = 0; i < s.n; i++) {
        // Room for this byte's escape (at most 6), then `…`, the quote and the newline (5).
        if (o + 6 + 5 > sizeof line) {
            memcpy(line + o, "\xe2\x80\xa6", 3);
            o += 3;
            break;
        }
        o += quote_byte(line + o, (unsigned char)s.p[i]);
    }
    line[o++] = '"';
    line[o++] = '\n';
    if (__atomic_test_and_set(&halting, __ATOMIC_SEQ_CST)) for (;;) pause();
    weir_dev_children_end();
    ssize_t w = write(2, line, o);
    (void)w;
    _exit(STATUS_FAILED);
}

// At the run's end, under the lock, with the status `status` it ends with: writes what the root
// `Stdout` holds, then a failure of the root `Stdout` or `Stderr` that no `try_write` answered
// fails a run that would end 0 (decision 14690): by SIGPIPE for a pipe nobody reads, else as a
// halt naming the stream and the error. A run ending with another status keeps it.
static void streams_end(int status) {
    errno = 0;
    int bad = fflush(stdout) != 0;
    stream_check(stdout, bad, &out_failed, errno, 0);
    int e = out_failed ? out_failed : err_failed;
    if (status != 0 || e == 0) return;
    if (pipe_fatal(e)) die_by_sigpipe();
    char msg[128];
    snprintf(msg, sizeof msg, "%s: %s", out_failed ? "standard output" : "standard error",
             strerror(e));
    halt_now(c_text(msg));
}

#if defined(WEIR_RT_LIBRARY)
// The library's name, and the host's hook for its panics: 0 where the host has none, 1 where it
// returned. The program's module has both (`emit_hook` in llvm/program.rs).
extern const char weir_rt_library[];
uint8_t weir_rt_host_panic(const char *msg, size_t len);

// Ends the process for a library, whose every end this is: the host's hook, handed `s`, and ` at
// <site>` when `at` names one, NUL-terminated, on this thread and with none of the library's locks
// held; then `abort`, after a line on fd 2 where there is no hook. A panic of the hook's own is
// not handed to it.
__attribute__((noreturn)) static void library_end(const char *what, Text s, const char *at) {
    static _Thread_local char ending = 0;
    if (rt_depth > 0) {
        rt_depth = 0;
        pthread_mutex_unlock(&rt_lock);
    }
    if (__atomic_load_n(&out_dirty, __ATOMIC_RELAXED) && ftrylockfile(stdout) == 0) {
        fflush(stdout);
        funlockfile(stdout);
    }
    char small[HALT_LINE_MAX];
    size_t site = at ? strlen(at) + 4 : 0;
    char *msg = s.n + site < sizeof small ? small : (char *)malloc(s.n + site + 1);
    if (!msg) {
        // Out of memory: as much of it as there is room for.
        msg = small;
        if (site + 1 > sizeof small) site = 0;
        s.n = sizeof small - 1 - site;
    }
    memcpy(msg, s.p, s.n);
    if (site) {
        memcpy(msg + s.n, " at ", 4);
        memcpy(msg + s.n + 4, at, site - 4);
    }
    size_t n = s.n + site;
    msg[n] = 0;
    if (!ending) {
        ending = 1;
        if (weir_rt_host_panic(msg, n)) abort();
    }
    // As `halt_now` writes it, in one write.
    char line[HALT_LINE_MAX];
    size_t o = (size_t)snprintf(line, sizeof line / 2, "%s: %s \"", weir_rt_library, what);
    if (o >= sizeof line / 2) o = sizeof line / 2 - 1;
    for (size_t i = 0; i < n; i++) {
        if (o + 6 + 5 > sizeof line) {
            memcpy(line + o, "\xe2\x80\xa6", 3);
            o += 3;
            break;
        }
        o += quote_byte(line + o, (unsigned char)msg[i]);
    }
    line[o++] = '"';
    line[o++] = '\n';
    ssize_t w = write(2, line, o);
    (void)w;
    abort();
}
#endif

// Ends the run with outcome `what` (`halt`, `unwind`, `inconclusive (deadlock)`, …), message `s`
// quoted after it when given, then ` at <site>` when `at` names one (a root panic, decision
// 4441), and `status`: with `--report` its outcome line and the trace on stdout, else the same
// line without `outcome: ` on stderr. The lock is kept to the end, so no other thread prints
// after it.
__attribute__((noreturn)) static void exit_with(const char *what, const Text *s, const char *at,
                                                int status) {
#if defined(WEIR_RT_LIBRARY)
    (void)status;
    library_end(s ? what : "halt", s ? *s : c_text(what), at);
#endif
    rt_exit_begin();
    weir_dev_children_end();
    FILE *to = report ? stdout : stderr;
    if (report) {
        out_sep();
        fputs("outcome: ", stdout);
    } else {
        fflush(stdout);
    }
    fputs(what, to);
    if (s) {
        fputc(' ', to);
        print_quoted(to, *s);
    }
    if (at) fprintf(to, " at %s", at);
    fputc('\n', to);
    if (report) print_trace();
    fflush(stdout);
    exit(status);
}

// A halt: the root `Process.abort`, a dynamic check's (`Terminator::Halt`), the runtime's own.
// Under a harness flag (`--report`, `--alloc-count-file`) the run ends as every outcome does
// (`exit_with`): the outcome line and trace after the program's output, the count written at
// exit. Otherwise it waits for no other thread (decision 5720): what the root `Stdout` buffered
// is written only when no other thread is in the runtime or in stdout's stdio (both locks
// tried, never waited for, and kept to the end), then `halt_now`. The root `Process.abort`'s
// row is `{halt}` (prelude.rs `ROOT`), which `realtime` admits: an abort in a `realtime`
// extent ends the process while another thread holds the runtime blocked writing to a full
// pipe, whose buffered output is then lost, as C's `abort` loses it. Another thread may still
// write in the instant before the `_exit`.
__attribute__((noreturn)) static void halt_text(Text s) {
#if defined(WEIR_RT_LIBRARY)
    library_end("halt", s, NULL);
#endif
    if (report || alloc_count_path) exit_with("halt", &s, NULL, STATUS_FAILED);
#if defined(WEIR_RT_SCHED)
    int in = weir_rt_enter_now();
#else
    int in = rt_depth > 0 || pthread_mutex_trylock(&rt_lock) == 0;
#endif
    if (in && ftrylockfile(stdout) == 0) {
        out_flush_locked();
    }
    halt_now(s);
}

__attribute__((noreturn))
void weir_rt_halt(const char *s) {
    halt_text(str_text(s));
}

// The runtime's own halt, `s` a C string.
__attribute__((noreturn)) RT_SHARED void rt_halt(const char *s) {
    halt_text(c_text(s));
}

// The run ends for the machine's sake, not the program's: the interpreter's `inconclusive`
// results (a deadlock, the simulated device's memory limit).
__attribute__((noreturn)) static void exit_inconclusive(const char *what) {
    char line[64];
    snprintf(line, sizeof line, "inconclusive (%s)", what);
    exit_with(line, NULL, NULL, STATUS_INCONCLUSIVE);
}

// The system had a thread for `started` of the `asked` of a `par`, and refused the next for error `e`.
// In one write, whatever stdout holds.
void weir_rt_tell_refused(int32_t e, int64_t started, int64_t asked) {
    char line[160];
    int n = snprintf(line, sizeof line, "weir: the system refused a thread: %s (%lld of %lld started)\n",
                     strerror(e), (long long)started, (long long)asked);
    if (n > 0 && (size_t)n < sizeof line && write(2, line, (size_t)n) < 0) return;
}
#if defined(WEIR_RT_SIM) && !defined(WEIR_RT_REPORT)
__attribute__((noreturn)) void weir_rt_inconclusive(const char *s, size_t n) {
    char what[64];
    snprintf(what, sizeof what, "%.*s", (int)n, s);
    exit_inconclusive(what);
}
#endif

#endif

// The most bytes a simulated file may grow to: the interpreter's `MAX_FILE_BYTES`.
#define SIM_MAX_FILE_BYTES ((uint64_t)1 << 24)

// No object is larger than `PTRDIFF_MAX` bytes, so pointer differences within one are defined; a
// larger request is an allocation failure like any other (systems.md §grow, decision 554).
static void *rt_malloc(size_t n) {
    void *p = n <= PTRDIFF_MAX ? malloc(n) : NULL;
    if (!p) rt_halt("out of memory");
    note_alloc();
    return p;
}

// glibc starts with blocks of 128 KiB and up mapped and a free top of the heap over 128 KiB given
// back, and raises both only after freeing a mapped block, to that block's size, never past
// 32 MiB: a program that makes and frees blocks of one size (a `Regex`'s 2 MiB lazy DFA caches)
// maps and unmaps them every time, and faults their pages in again. Starting at glibc's own
// ceiling keeps such blocks in the heap (decision 14221).
// Darwin's allocator has no such thresholds to set (`mallopt` is glibc's): its large blocks come
// from its own cache of mappings. A library's heap is its host's to tune.
#if !defined(__APPLE__) && !defined(WEIR_RT_LIBRARY)
#define RT_MMAP_THRESHOLD ((int)32 << 20)
#define RT_TRIM_THRESHOLD ((int)64 << 20)

__attribute__((constructor)) static void rt_malloc_thresholds(void) {
    mallopt(M_MMAP_THRESHOLD, RT_MMAP_THRESHOLD);
    mallopt(M_TRIM_THRESHOLD, RT_TRIM_THRESHOLD);
}
#endif

// What `malloc` aligns every block to: glibc's `MALLOC_ALIGNMENT` on x86-64 (2 * sizeof(size_t)),
// and Darwin's on arm64 (its tiny quantum, 16 bytes).
#define MALLOC_ALIGN 16

// A root block of no bytes at alignment `align` (at most 4096, W-Align): the address
// `max(align, MALLOC_ALIGN)`, non-null, aligned as a block of that layout is and no more, where
// the interpreter puts a root block's base (decision 3871), and below the lowest address Linux
// maps (`vm.mmap_min_addr`, 64 KiB) or Darwin does (its `__PAGEZERO`, 4 GiB on arm64), so no heap
// block is there. Nothing is read or written through it: it holds no byte.
#define ZERO_BLOCK_MAX 4096
#define ZERO_BLOCK(align) ((void *)(uintptr_t)((align) > MALLOC_ALIGN ? (align) : MALLOC_ALIGN))
#define IS_ZERO_BLOCK(p) ((uintptr_t)(p) <= ZERO_BLOCK_MAX)

// `n` bytes aligned to `align` past `MALLOC_ALIGN` (a power of two) by `posix_memalign`, as
// Rust's `System` allocator does (it prefers it to `aligned_alloc`, whose supported alignments and
// sizes vary by libc); NULL on failure. Not counted: harness memory uses it as it is.
static void *harness_alloc_aligned(size_t n, size_t align) {
    void *p = NULL;
    if (align > PTRDIFF_MAX || n > (size_t)PTRDIFF_MAX - align) return NULL;
    if (posix_memalign(&p, align, n ? n : 1) != 0) return NULL;
    return p;
}

// `n` bytes aligned to `align`, counted as `rt_malloc` is: `malloc` up to `MALLOC_ALIGN`,
// `posix_memalign` past it.
static void *rt_alloc_aligned(size_t n, size_t align) {
    if (align <= MALLOC_ALIGN) return rt_malloc(n);
    void *p = harness_alloc_aligned(n, align);
    if (!p) rt_halt("out of memory");
    note_alloc();
    return p;
}

#if !defined(WEIR_RT_REPORT)
static void write_alloc_count(void) {
    FILE *f = alloc_count_file ? alloc_count_file : fopen(alloc_count_path, "wb");
    if (!f) return;
    fprintf(f, "%llu %lld\n", (unsigned long long)alloc_count, (long long)heap_live);
    fclose(f);
}

// A root `Panic`'s panic: halts with `s` at `at`, the user's code's `SourceMap::site` (null
// where none reached it), as the interpreter's `Stop::Fatal` does.
__attribute__((noreturn)) static void fatal_text(Text s, const char *at) {
    rt_exit_begin();
    if (report) push_fmt("fatal:", s);
    exit_with("halt", &s, at, STATUS_FAILED);
}

__attribute__((noreturn))
void weir_rt_fatal(const char *s, const char *at) {
    fatal_text(str_text(s), at);
}

// A root `Panic`'s failed bounds check (decision 4442): `weir_rt_fatal` with the message the
// interpreter's `trigger_bounds` formats.
__attribute__((noreturn))
void weir_rt_fatal_bounds(int64_t index, int64_t len, const char *at) {
    char msg[96];
    snprintf(msg, sizeof msg, "index out of bounds: the len is %llu but the index is %llu",
             (unsigned long long)len, (unsigned long long)index);
    fatal_text(c_text(msg), at);
}

// The most bytes of a `panic_detail` the halt copies (`PANIC_DETAIL_MAX` in syntax/builtin.rs).
#define PANIC_DETAIL_MAX 4096

// A root `Panic`'s `panic_detail`: `weir_rt_fatal` with `m: <detail>`, the detail's first
// `PANIC_DETAIL_MAX` bytes as `trace_text` writes them and `…` past them, as the interpreter's
// `trigger_detail` formats it; the copy is made here, before anything is destroyed.
__attribute__((noreturn))
void weir_rt_fatal_detail(const char *m, const char *b, int64_t n, const char *at) {
    size_t len = n > 0 ? (size_t)n : 0;
    int cut = len > PANIC_DETAIL_MAX;
    if (cut) len = PANIC_DETAIL_MAX;
    Text what = str_text(m);
    char *s = (char *)malloc(what.n + 2 + 3 * len + 3);
    if (!s) fatal_text(what, at);
    memcpy(s, what.p, what.n);
    memcpy(s + what.n, ": ", 2);
    size_t o = what.n + 2;
    o += trace_text(s + o, (const unsigned char *)b, len);
    if (cut) {
        memcpy(s + o, "\xe2\x80\xa6", 3);
        o += 3;
    }
    fatal_text((Text){ s, o }, at);
}

__attribute__((noreturn))
void weir_rt_unwind(const char *s) {
    Text t = str_text(s);
    exit_with("unwind", &t, NULL, STATUS_FAILED);
}

// `main`'s value: with `--report`, its outcome line, the value printed between these two, then
// the trace; false without, when a value prints nothing and the process exits 0.
static int out_begin(void) {
    if (!report) {
        rt_enter();
        streams_end(0);
        rt_leave();
        return 0;
    }
    rt_enter();
    out_sep();
    fputs("outcome: value ", stdout);
    return 1;
}

static void out_end(void) {
    fputc('\n', stdout);
    print_trace();
    streams_end(0);
    rt_leave();
}

void weir_rt_out_unit(void) {
    if (!out_begin()) return;
    fputs("()", stdout);
    out_end();
}

void weir_rt_out_int(int64_t n) {
    if (!out_begin()) return;
    fprintf(stdout, "%lld", (long long)n);
    out_end();
}

void weir_rt_out_uint(uint64_t n) {
    if (!out_begin()) return;
    fprintf(stdout, "%llu", (unsigned long long)n);
    out_end();
}

// Whether `d * 10^q` reads back as `x`, positive and finite (`strtof` rounds once to an `f32`).
static int float_reads_back(uint64_t d, int q, double x, uint8_t f32) {
    char s[48];
    snprintf(s, sizeof s, "%llue%d", (unsigned long long)d, q);
    return f32 ? strtof(s, NULL) == (float)x : strtod(s, NULL) == x;
}

// Whether `x` lies exactly halfway above `d`, its first `n` significant digits: its exact
// expansion (at most 767 significant digits) continues with a 5 and nothing else.
static int float_tie_above(double x, uint64_t d, int n) {
    char s[800];
    snprintf(s, sizeof s, "%.780e", x);
    const char *c = s;
    uint64_t lead = 0;
    for (int k = 0; k < n; c++) {
        if (*c == '.') continue;
        lead = lead * 10 + (uint64_t)(*c - '0');
        k++;
    }
    if (*c == '.') c++;
    if (lead != d || *c++ != '5') return 0;
    while (*c == '0') c++;
    return *c == 'e';
}

// `float::display` (src/float.rs): the shortest digits that read back as the value, the closest
// of them, a tie broken upward, in Rust's `{:?}` layout. Of each length the correctly rounded
// digits are the closest, and if they do not read back only their neighbour across the value
// can; `%e` breaks a tie to even, so an exact tie rounded down takes the neighbour above when it
// reads back too. Writes at most 32 bytes into `buf`, its NUL included, and returns the length.
size_t weir_rt_print_float(char *buf, uint64_t bits, uint8_t f32) {
    double x;
    int neg;
    if (f32) {
        uint32_t b = (uint32_t)bits;
        float f;
        memcpy(&f, &b, sizeof f);
        x = f;
        neg = (int)(b >> 31);
    } else {
        memcpy(&x, &bits, sizeof x);
        neg = (int)(bits >> 63);
    }
    if (isnan(x)) return (size_t)snprintf(buf, 32, "NaN");
    if (isinf(x)) return (size_t)snprintf(buf, 32, neg ? "-inf" : "inf");
    char *p = buf;
    if (neg) *p++ = '-';
    x = fabs(x);
    if (x == 0) return (size_t)(p - buf) + (size_t)snprintf(p, 8, "0.0");
    uint64_t d = 0;
    int q = 0;
    for (int n = 1; n <= (f32 ? 9 : 17); n++) {
        char s[40];
        snprintf(s, sizeof s, "%.*e", n - 1, x);
        const char *c = s;
        for (d = 0; *c != 'e'; c++) {
            if (*c != '.') d = d * 10 + (uint64_t)(*c - '0');
        }
        q = atoi(c + 1) - (n - 1);
        if (float_reads_back(d, q, x, f32)) {
            if (float_reads_back(d + 1, q, x, f32) && float_tie_above(x, d, n)) d++;
            break;
        }
        if (d > 1 && float_reads_back(d - 1, q, x, f32)) {
            d--;
            break;
        }
        if (float_reads_back(d + 1, q, x, f32)) {
            d++;
            break;
        }
    }
    while (d % 10 == 0) {
        d /= 10;
        q++;
    }
    char ds[24];
    int len = snprintf(ds, sizeof ds, "%llu", (unsigned long long)d);
    int e = q + len - 1;
    size_t at = (size_t)(p - buf);
    if (e >= 16 || e < -4) {
        const char *dot = len > 1 ? "." : "";
        return at + (size_t)snprintf(p, 28, "%c%s%se%d", ds[0], dot, ds + 1, e);
    }
    if (e < 0) return at + (size_t)snprintf(p, 28, "0.%.*s%s", -e - 1, "000", ds);
    if (len <= e + 1) {
        return at + (size_t)snprintf(p, 28, "%s%.*s.0", ds, e + 1 - len, "000000000000000");
    }
    return at + (size_t)snprintf(p, 28, "%.*s.%s", e + 1, ds, ds + e + 1);
}

void weir_rt_out_float(uint64_t bits, uint8_t f32) {
    char buf[32];
    weir_rt_print_float(buf, bits, f32);
    if (!out_begin()) return;
    fputs(buf, stdout);
    out_end();
}

void weir_rt_out_bool(uint8_t b) {
    if (!out_begin()) return;
    fputs(b ? "true" : "false", stdout);
    out_end();
}

void weir_rt_out_str(const char *s) {
    if (!out_begin()) return;
    print_quoted(stdout, str_text(s));
    out_end();
}

// A `char` as its literal, as `syntax::encode_char` writes it: the escapes of `\n \r \t \0 \\
// \'`, `\xHH` for the other ASCII controls, else the character's UTF-8 bytes.
static void print_char(FILE *to, uint32_t c) {
    fputc('\'', to);
    switch (c) {
    case '\n': fputs("\\n", to); break;
    case '\r': fputs("\\r", to); break;
    case '\t': fputs("\\t", to); break;
    case 0: fputs("\\0", to); break;
    case '\\': fputs("\\\\", to); break;
    case '\'': fputs("\\'", to); break;
    default:
        if (c < 0x20 || c == 0x7f) {
            fprintf(to, "\\x%02x", (unsigned int)c);
        } else if (c < 0x80) {
            fputc((int)c, to);
        } else if (c < 0x800) {
            fputc((int)(0xC0 | c >> 6), to);
            fputc((int)(0x80 | (c & 0x3F)), to);
        } else if (c < 0x10000) {
            fputc((int)(0xE0 | c >> 12), to);
            fputc((int)(0x80 | (c >> 6 & 0x3F)), to);
            fputc((int)(0x80 | (c & 0x3F)), to);
        } else {
            fputc((int)(0xF0 | c >> 18), to);
            fputc((int)(0x80 | (c >> 12 & 0x3F)), to);
            fputc((int)(0x80 | (c >> 6 & 0x3F)), to);
            fputc((int)(0x80 | (c & 0x3F)), to);
        }
    }
    fputc('\'', to);
}

void weir_rt_out_char(uint64_t c) {
    if (!out_begin()) return;
    print_char(stdout, (uint32_t)c);
    out_end();
}

void weir_rt_out_tag(const char *s) {
    if (!out_begin()) return;
    fputs(s, stdout);
    out_end();
}

// The array at `p` whose levels' `(length, stride)` pairs, outermost first, are the `depth`
// pairs at `dims`: `[e0, e1, …]`, an inner level as an array, each scalar element as `main`
// returning one prints it. `kind` is the element's form (llvm.rs `elem_kind`): 0 `Unit`, 1
// signed and 2 unsigned integers and 3 floats of the innermost stride's bytes, 4 `Bool`,
// 5 `Str`, 6 an opaque value printing `tag`.
static void out_elems(const char *p, const int64_t *dims, int64_t depth, uint8_t kind,
                      const char *tag) {
    int64_t n = dims[0], stride = dims[1];
    fputc('[', stdout);
    for (int64_t i = 0; i < n; i++, p += stride) {
        if (i > 0) fputs(", ", stdout);
        if (depth > 1) {
            out_elems(p, dims + 2, depth - 1, kind, tag);
            continue;
        }
        uint64_t bits = 0;
        if (kind >= 1 && kind <= 3) memcpy(&bits, p, (size_t)stride);
        int sh = 64 - 8 * (int)stride;
        char buf[32];
        const char *s = NULL;
        switch (kind) {
        case 0: fputs("()", stdout); break;
        case 1: fprintf(stdout, "%lld", (long long)((int64_t)(bits << sh) >> sh)); break;
        case 2: fprintf(stdout, "%llu", (unsigned long long)bits); break;
        case 3:
            weir_rt_print_float(buf, bits, stride == 4);
            fputs(buf, stdout);
            break;
        case 4: fputs(*p ? "true" : "false", stdout); break;
        case 7: {
            uint32_t c;
            memcpy(&c, p, sizeof c);
            print_char(stdout, c);
            break;
        }
        case 5:
            memcpy(&s, p, sizeof s);
            print_quoted(stdout, str_text(s));
            break;
        default: fputs(tag, stdout); break;
        }
    }
    fputc(']', stdout);
}

// `main`'s `Array[n1] … Array[nk] T` at `p` (R-Array), as the interpreter shows it
// (`out_elems`).
void weir_rt_out_array(const char *p, const int64_t *dims, int64_t depth, uint8_t kind,
                       const char *tag) {
    if (!out_begin()) return;
    out_elems(p, dims, depth, kind, tag);
    out_end();
}

// The next answer of the `--coins` path; under the runtime lock.
static uint8_t coin_answer(void) {
    uint8_t c = coins_next < coins_n && coins_true[coins_next] == coins_pos;
    coins_next += c;
    coins_pos++;
    return c;
}

uint8_t weir_rt_coin(void) {
    rt_enter();
    uint8_t c = coin_answer();
    rt_leave();
    return c;
}

// `choice(n)`: as the interpreter's chain, each coin answer `true` moving past one option.
int64_t weir_rt_choice(int64_t n) {
    rt_enter();
    int64_t i = 0;
    while (i + 1 < n && coin_answer()) i++;
    rt_leave();
    return i;
}

#endif

// The simulated thread this OS thread runs as (a `par` branch's fresh id, `fresh_id`), which the
// locks name as their owner.
RT_SHARED _Thread_local int64_t cur_thread = 0;
#if !defined(WEIR_RT_SCHED)
static int64_t thread_count = 0; // atomic

static int64_t fresh_id(void) {
    return __atomic_add_fetch(&thread_count, 1, __ATOMIC_RELAXED);
}
#endif

// An abort left a `par` branch (R-Par clause 9): the checker rejects every such program, and the
// run halts as the interpreter's does, after the join.
__attribute__((noreturn))
void weir_rt_par_escape(void) {
    rt_exit_begin();
    rt_halt("abort `abort` escaped a `par` branch");
}

// A frame chunk's size (`src/layout.rs` `FRAME_CHUNK`: 2048 bytes aligned to 16), the smallest
// class of the root's per-thread chunk cache (`chunk_cache`, below).
#define FRAME_CHUNK_LOG 11
#if !defined(WEIR_RT_HEAP)
static inline void *chunk_take(int cls, uint64_t size, uint64_t align);
static inline int chunk_keep(void *p, int cls, uint64_t size);

// The root's `alloc` of `Layout { size, align }`: `malloc` up to `MALLOC_ALIGN`, `posix_memalign`
// past it, as Rust's `System` allocator does (decision 3870). `size` is the program's byte count,
// unsigned: an overflowed count reaches here as at least 2^63 (`SizeOf` saturates) and fails here,
// never wrapping to a small block. A frame chunk's size is first served from the chunk cache,
// which `weir_rt_heap_free` fills: a frame chunk through a user `Alloc` forwarding to the root
// is one per suspending recursive call, and `malloc(2048)` is past glibc's per-thread cache.
// A request below a chunk's size tests nothing more than it did before the cache. A block of no
// bytes (an empty `Buf`'s) is no heap block but the address `ZERO_BLOCK` names, still counted as
// an allocation (decision 14224).
void *weir_rt_heap_alloc(uint64_t size, uint64_t align) {
    void *p;
    if (__builtin_expect(size >= ((uint64_t)1 << FRAME_CHUNK_LOG), 0)) {
        if (size > PTRDIFF_MAX) rt_halt("out of memory");
        if (size == ((uint64_t)1 << FRAME_CHUNK_LOG) && (p = chunk_take(0, size, align))) {
            goto counted;
        }
    }
    if (size == 0) {
        p = ZERO_BLOCK(align);
        note_alloc();
        goto counted;
    }
    p = rt_alloc_aligned((size_t)size, (size_t)align);
counted:
    if (alloc_count_path) heap_live++;
    return p;
}

// The block a frame chunk's `free` is giving back on this thread (`weir_rt_frame_chunk_free`),
// while that runs: a user `Alloc` forwarding it to the root reaches `weir_rt_heap_free` with
// it, and it joins the chunk cache: a block a frame chunk's `alloc` handed out holds at least a
// chunk (`fitted`). Any other block's `free` pays one compare for it.
static _Thread_local void *frame_freeing = NULL;

void weir_rt_heap_free(void *p) {
    if (p && alloc_count_path) heap_live--;
    if (__builtin_expect(p == frame_freeing, 0) && p
        && chunk_keep(p, 0, (uint64_t)1 << FRAME_CHUNK_LOG)) {
        return;
    }
    if (IS_ZERO_BLOCK(p)) return;
    free(p);
}

// The largest block `weir_rt_heap_realloc` moves itself (`alloc`, copy, `free`) instead of
// calling `realloc`: a tuning threshold, not the page size (decision 1422 swept 1, 4 and 16 KiB).
// glibc's `realloc` of a small block costs more than the `malloc`, copy and `free` it would
// replace (tcache), and its in-place growth saves only a small copy.
#define HEAP_REALLOC_COPY_MAX 4096

// `weir_rt_heap_realloc` past `HEAP_REALLOC_COPY_MAX`: the block at `p`, `old` bytes, grown or
// shrunk in place, extended, or moved (glibc `mremap`s a mapped one), counted as one allocation
// as the `alloc` it replaces is, so `alloc_count` is the same whichever way the block went.
// glibc's `realloc` keeps only `MALLOC_ALIGN` for a block it moves within the heap, but one it
// grows in place keeps its address and one it `mremap`s keeps its offset in the page, so a block
// aligned past `MALLOC_ALIGN` (`realloc_raw`'s alignment operand, decision 9560) is `realloc`ed
// too and moved to a fresh aligned block, a second copy, only where `realloc` left it misaligned;
// Rust's `System::realloc` always takes the fresh block, a full copy where `mremap` copies
// nothing. A count past `PTRDIFF_MAX` fails as in `rt_malloc`. A block of no bytes is no heap
// block: its growth is a fresh one.
__attribute__((noinline)) static void *heap_realloc_big(void *p, uint64_t old, uint64_t size,
                                                        uint64_t align) {
    if (old == 0) {
        if (size > PTRDIFF_MAX) rt_halt("out of memory");
        return rt_alloc_aligned((size_t)size, (size_t)align);
    }
    void *q = size <= PTRDIFF_MAX ? realloc(p, size ? (size_t)size : 8) : NULL;
    if (!q) rt_halt("out of memory");
    if (align > MALLOC_ALIGN && ((uintptr_t)q & (uintptr_t)(align - 1)) != 0) {
        void *r = rt_alloc_aligned(size ? (size_t)size : 8, (size_t)align);
        memcpy(r, q, (size_t)(old < size ? old : size));
        free(q);
        return r;
    }
    note_alloc();
    return q;
}

// `realloc_raw` on the root (decision 1241), one call at the program's growth site. A block of up
// to `HEAP_REALLOC_COPY_MAX` bytes is moved as `weir_rt_heap_alloc`, a copy and
// `weir_rt_heap_free` would move it, counted alike, in this one frame: a wrapper calling those
// two cost 34 instructions a growth against 16 for their calls at the site (decision 1422), so
// the common case (an alignment `malloc` keeps, a new size above 0) calls only `malloc`, `memcpy`
// and `free`, and no canary guards a frame that holds no array.
__attribute__((no_stack_protector))
void *weir_rt_heap_realloc(void *p, uint64_t old, uint64_t size, uint64_t align) {
    if (__builtin_expect(size > HEAP_REALLOC_COPY_MAX, 0)) {
        return heap_realloc_big(p, old, size, align);
    }
    void *q;
    if (__builtin_expect(size != 0 && align <= MALLOC_ALIGN, 1)) {
        q = rt_malloc((size_t)size);
    } else if (size == 0) {
        q = ZERO_BLOCK(align);
        note_alloc();
    } else {
        q = rt_alloc_aligned((size_t)size, (size_t)align);
    }
    // `weir_rt_heap_alloc` counts the new block live and `weir_rt_heap_free` the old one dead,
    // which only a null `p` leaves unbalanced.
    if (__builtin_expect(!p, 0) && alloc_count_path) heap_live++;
    // A growth from no bytes (a fresh `Buf`'s first) copies nothing: no call of `memcpy`.
    size_t len = (size_t)(old < size ? old : size);
    if (__builtin_expect(len != 0, 1)) memcpy(q, p, len);
    if (__builtin_expect(p == frame_freeing, 0) && p
        && chunk_keep(p, 0, (uint64_t)1 << FRAME_CHUNK_LOG)) {
        return q;
    }
    if (!IS_ZERO_BLOCK(p)) free(p);
    return q;
}

// Root-heap task frames (`HeapAllocFrame`, decision 1742) come from per-thread magazines: a freed
// frame goes onto the freeing thread's magazine of its size class, an allocation takes from its
// own thread's magazine first, a full magazine moves whole to a depot under one short lock, and a
// thread whose magazine is empty takes a whole one from there. A spawner and the workers that run
// and free its tasks thus pass frames a magazine at a time, where every cross-thread `free` took
// glibc's arena lock (decision 1741: half of `Pool`'s four-worker CPU on short tasks). A frame's
// free names the size its allocation asked for (a task frame's header holds it), so both find the
// same class, of blocks of exactly the class's size. A hit counts one allocation as malloc does,
// so `alloc_count` is a property of the program, not of which thread's magazine served it.
//
// Classes: 32, 48, ..., 512 bytes (31), then eight per doubling up to 16 KiB (40: 576, 640, ...,
// 1024, 1152, ..., 6656, ..., 16384; at most 12.5% over the request); a larger frame is a plain
// heap block. A magazine holds 64 frames, or 64 KiB of larger ones (at least 4).
#define FRAME_SMALL 31
#define FRAME_CLASSES (FRAME_SMALL + 5 * 8)
#define FRAME_MAX ((uint64_t)16384)
#define FRAME_MAG 64
#define FRAME_MAG_BYTES ((size_t)64 << 10)
// The most bytes of whole magazines the depot keeps, as `CHUNK_RETAIN` for arena chunks: what a
// burst of tasks leaves resident once they finished. Past it a magazine goes back to `free`.
#define FRAME_RETAIN ((size_t)32 << 20)

// A free frame: its magazine's next, and on a magazine's first block in the depot, the next
// magazine and this one's length.
typedef struct WeirFreeFrame {
    struct WeirFreeFrame *next;
    struct WeirFreeFrame *mag_next;
    uint64_t mag_len;
} WeirFreeFrame;

typedef struct WeirMag {
    WeirFreeFrame *head;
    uint64_t len;
} WeirMag;

static _Thread_local WeirMag frame_mags[FRAME_CLASSES];
static _Thread_local uint8_t frame_mags_keyed = 0;
static pthread_key_t frame_key;
static pthread_once_t frame_once = PTHREAD_ONCE_INIT;
static pthread_mutex_t depot_lock = RT_SPIN_MUTEX_INITIALIZER;
static WeirFreeFrame *depot[FRAME_CLASSES]; // atomic hint outside `depot_lock`
static size_t depot_bytes = 0;

static inline size_t frame_class_size(int c) {
    if (c < FRAME_SMALL) return (size_t)(c + 2) << 4;
    int d = c - FRAME_SMALL;
    return (size_t)(9 + d % 8) << (6 + d / 8);
}

// The class of a frame of `size` bytes (at most `FRAME_MAX`).
static inline int frame_class(uint64_t size) {
    if (size <= 512) return size <= 32 ? 0 : (int)((size + 15) >> 4) - 2;
    // 2^lg < size <= 2^(lg+1), 9 <= lg <= 13: step 2^(lg-3), (size-1) >> (lg-3) in 8..15.
    int lg = 63 - __builtin_clzll(size - 1);
    return FRAME_SMALL + (lg - 9) * 8 + (int)(((size - 1) >> (lg - 3)) & 7);
}

// The most frames a magazine of class `c` holds: 64 up to 1 KiB, else 64 KiB of them.
static inline uint64_t frame_mag_cap(int c) {
    if (c < FRAME_SMALL + 8) return FRAME_MAG;
    size_t n = FRAME_MAG_BYTES / frame_class_size(c);
    return n < 4 ? 4 : n;
}

// Hands magazine `head` of `len` frames of class `c` to the depot, or to `free` past its cap.
static void depot_put(int c, WeirFreeFrame *head, uint64_t len) {
    size_t bytes = (size_t)len * frame_class_size(c);
    pthread_mutex_lock(&depot_lock);
    int kept = depot_bytes + bytes <= FRAME_RETAIN;
    if (kept) {
        head->mag_next = depot[c];
        head->mag_len = len;
        __atomic_store_n(&depot[c], head, __ATOMIC_RELAXED);
        depot_bytes += bytes;
    }
    pthread_mutex_unlock(&depot_lock);
    while (!kept && head) {
        WeirFreeFrame *next = head->next;
        free(head);
        head = next;
    }
}

// At a thread's end its magazines go to the depot.
static void frame_mags_drop(void *unused) {
    (void)unused;
    for (int c = 0; c < FRAME_CLASSES; c++) {
        if (frame_mags[c].head) depot_put(c, frame_mags[c].head, frame_mags[c].len);
        frame_mags[c] = (WeirMag){NULL, 0};
    }
    frame_mags_keyed = 0;
}

static void frame_key_init(void) {
    pthread_key_create(&frame_key, frame_mags_drop);
}

// A frame of `size` bytes aligned to `align`, its layout's (`frame.rs`). A magazine's frame
// serves a request aligned past `MALLOC_ALIGN` only when its address happens to be aligned
// enough, as mimalloc's `mi_malloc_aligned` first tries its free list; else a fresh block of the
// class's size, which can join any magazine of the class once freed.
void *weir_rt_frame_alloc(uint64_t size, uint64_t align) {
    if (size > FRAME_MAX) return rt_alloc_aligned((size_t)size, (size_t)align);
    int c = frame_class(size);
    WeirMag *m = &frame_mags[c];
    if (!m->head && __atomic_load_n(&depot[c], __ATOMIC_RELAXED)) {
        pthread_mutex_lock(&depot_lock);
        WeirFreeFrame *mag = depot[c];
        if (mag) {
            __atomic_store_n(&depot[c], mag->mag_next, __ATOMIC_RELAXED);
            depot_bytes -= (size_t)mag->mag_len * frame_class_size(c);
            m->head = mag;
            m->len = mag->mag_len;
        }
        pthread_mutex_unlock(&depot_lock);
    }
    WeirFreeFrame *b = m->head;
    if (!b || ((uintptr_t)b & (align - 1)) != 0) {
        return rt_alloc_aligned(frame_class_size(c), (size_t)align);
    }
    m->head = b->next;
    m->len--;
    note_alloc();
    return b;
}

// `size` is what the frame's allocation asked for.
void weir_rt_frame_free(void *p, uint64_t size) {
    if (size > FRAME_MAX) {
        free(p);
        return;
    }
    int c = frame_class(size);
    WeirMag *m = &frame_mags[c];
    if (m->len == frame_mag_cap(c)) {
        depot_put(c, m->head, m->len);
        *m = (WeirMag){NULL, 0};
    }
    if (!frame_mags_keyed) {
        pthread_once(&frame_once, frame_key_init);
        pthread_setspecific(frame_key, (void *)1);
        frame_mags_keyed = 1;
    }
    WeirFreeFrame *b = (WeirFreeFrame *)p;
    b->next = m->head;
    m->head = b;
    m->len++;
}

// A frame chunk (R-FrameAlloc, `src/layout.rs` `FRAME_CHUNK`) through the frame capability's
// backing pair: its `alloc` of `Layout { size, align }`, which a user handler's trampoline
// fits to the request or halts, and an arena or pool bumps or boxes.
void *weir_rt_frame_chunk(WeirBacking backing, void *env, uint64_t size, uint64_t align) {
    return backing(env, NULL, size, align);
}

// A frame larger than its chunk or aligned past it (R-FrameAlloc clause 15): the whole frame
// comes through the backing pair, one request of the frame's own layout rounded up to whole
// chunks (`size`, `align` the chunk's), so the capability serves every frame byte and its
// `alloc` runs once, as for a chunk (the interpreter, knowing no native frame size, asks for one
// chunk). The layout is kept until the frame goes back, which `weir_rt_frame_chunk_free` looks up.
typedef struct WeirOverFrame {
    void *frame;
    uint64_t size, align;
    struct WeirOverFrame *next;
} WeirOverFrame;
static WeirOverFrame *over_frames = NULL;
static int64_t over_count = 0; // atomic: whether a chunk free must look the frame up
static pthread_mutex_t over_lock = PTHREAD_MUTEX_INITIALIZER;

void *weir_rt_frame_chunk_over(WeirBacking backing, void *env, uint64_t size, uint64_t align,
                               uint64_t fsize, uint64_t falign) {
    uint64_t osize = (fsize + size - 1) / size * size;
    uint64_t oalign = falign > align ? falign : align;
    WeirOverFrame *o = (WeirOverFrame *)malloc(sizeof(WeirOverFrame));
    if (!o) rt_halt("out of memory");
    void *frame = backing(env, NULL, osize, oalign);
    o->frame = frame;
    o->size = osize;
    o->align = oalign;
    pthread_mutex_lock(&over_lock);
    o->next = over_frames;
    over_frames = o;
    __atomic_add_fetch(&over_count, 1, __ATOMIC_RELEASE);
    pthread_mutex_unlock(&over_lock);
    return frame;
}

// A frame chunk back through the pair it came from: its `free`, of the layout an over-sized
// frame was taken at (`weir_rt_frame_chunk_over`).
void weir_rt_frame_chunk_free(WeirBacking backing, void *env, void *p, uint64_t size, uint64_t align) {
    if (__atomic_load_n(&over_count, __ATOMIC_ACQUIRE)) {
        pthread_mutex_lock(&over_lock);
        for (WeirOverFrame **at = &over_frames; *at; at = &(*at)->next) {
            WeirOverFrame *o = *at;
            if (o->frame == p) {
                *at = o->next;
                __atomic_sub_fetch(&over_count, 1, __ATOMIC_RELEASE);
                size = o->size;
                align = o->align;
                free(o);
                break;
            }
        }
        pthread_mutex_unlock(&over_lock);
    }
    // A chunk joins the root's chunk cache if the backing forwards it there
    // (`weir_rt_heap_free`); an over-sized frame's block goes back to `free`. A `free` clause
    // cannot suspend, so no other chunk's `free` runs inside this one.
    frame_freeing = size == ((uint64_t)1 << FRAME_CHUNK_LOG) ? p : NULL;
    backing(env, p, size, align);
    frame_freeing = NULL;
}
#endif

// Arena chunks are powers of two from 4 KiB to 1 MiB, doubling per refill; a request larger than
// that takes a chunk of its own size. `src/interp/storage.rs` states the same policy.
#define CHUNK_MIN_LOG 12
#define CHUNK_MAX_LOG 20
// The chunk cache's classes: a frame chunk's size (class 0), then the arena chunks'.
#define CACHE_CLASSES (CHUNK_MAX_LOG - FRAME_CHUNK_LOG + 1)
_Static_assert(FRAME_CHUNK_LOG + 1 == CHUNK_MIN_LOG, "the cache's classes are contiguous");
// A chunk's header, before its first allocation: 16 bytes, so that allocation is 16-aligned, or
// padded to its own alignment past that (`weir_rt_arena_refill`).
#define CHUNK_HDR ((sizeof(WeirChunk) + 15) & ~(size_t)15)
// The most bytes of freed chunks a thread keeps: what a burst of arena use leaves resident once
// its arenas are gone. Below it, a destroyed arena's chunks serve the next refills instead of
// going back to malloc, whose heap-top trimming faulted every page back in per round (decision
// 492).
#define CHUNK_RETAIN ((size_t)32 << 20)

static unsigned log2_floor(size_t n) {
    return 63u - (unsigned)__builtin_clzll((unsigned long long)n);
}

#if !defined(WEIR_RT_HEAP)

// The root's freed chunks by size class, most recently freed first (warmest), per thread: a
// chunk goes back to the cache of the thread that frees it, and no lock is taken. A cache hit is
// one allocation event as malloc is, so `alloc_count` stays a property of the program, not of
// the schedule that filled the cache. A thread's cache is freed when it exits. Every cached block
// came from `malloc` or `posix_memalign`, so one past `CHUNK_RETAIN` goes back to `free`.
static _Thread_local WeirChunk *chunk_cache[CACHE_CLASSES];
static _Thread_local size_t chunk_cached = 0;
// Whether this thread's cache is registered to be freed at its exit (`chunk_key`): once, as
// `frame_mags_keyed`, not at every refill of an emptied cache.
static _Thread_local uint8_t chunk_keyed = 0;
static pthread_key_t chunk_key;
static pthread_once_t chunk_once = PTHREAD_ONCE_INIT;

static void chunk_cache_drop(void *unused) {
    (void)unused;
    for (unsigned i = 0; i < CACHE_CLASSES; i++) {
        WeirChunk *c = chunk_cache[i];
        while (c) {
            WeirChunk *next = c->next;
            free(c);
            c = next;
        }
        chunk_cache[i] = NULL;
    }
    chunk_cached = 0;
    chunk_keyed = 0;
}

static void chunk_key_init(void) {
    pthread_key_create(&chunk_key, chunk_cache_drop);
}

// The cache class of a block of `size` bytes, or -1: a frame chunk's or an arena chunk's size.
static int chunk_class(uint64_t size) {
    if (size < ((uint64_t)1 << FRAME_CHUNK_LOG) || size > ((uint64_t)1 << CHUNK_MAX_LOG)
        || (size & (size - 1)) != 0) {
        return -1;
    }
    return (int)log2_floor((size_t)size) - FRAME_CHUNK_LOG;
}

// The warmest cached block of class `cls` (`size` bytes) for a request aligned to `align`,
// counted as an allocation; NULL when there is none or it is not aligned enough.
__attribute__((always_inline)) static inline void *chunk_take(int cls, uint64_t size, uint64_t align) {
    WeirChunk *c = cls >= 0 ? chunk_cache[cls] : NULL;
    if (!c || ((uintptr_t)c & (uintptr_t)(align - 1)) != 0) return NULL;
    chunk_cache[cls] = c->next;
    chunk_cached -= (size_t)size;
    note_alloc();
    return c;
}

// Keeps freed block `p` of class `cls` (`size` bytes) in the cache, unless that would pass
// `CHUNK_RETAIN`: whether it was kept.
__attribute__((always_inline)) static inline int chunk_keep(void *p, int cls, uint64_t size) {
    if (cls < 0 || chunk_cached + (size_t)size > CHUNK_RETAIN) return 0;
    if (!chunk_keyed) {
        pthread_once(&chunk_once, chunk_key_init);
        pthread_setspecific(chunk_key, (void *)1);
        chunk_keyed = 1;
    }
    WeirChunk *c = (WeirChunk *)p;
    c->next = chunk_cache[cls];
    chunk_cache[cls] = c;
    chunk_cached += (size_t)size;
    return 1;
}

// The root `Alloc` as a region owner's backing: `alloc` and `free` of the root heap, with a
// per-thread cache of chunk-sized blocks. The cache keeps chunks by size alone: its warmest chunk
// serves a request aligned past `MALLOC_ALIGN` only when its address is aligned enough (as
// mimalloc's `mi_malloc_aligned` first tries its free list), else a fresh aligned block, which
// joins the cache once freed. Arenas ask for 16 unless one of their requests asked for more, so
// the common chunks share one cache and a hit is the cost it was.
void *weir_rt_root_backing(void *env, void *p, uint64_t size, uint64_t align) {
    (void)env;
    int cls = chunk_class(size);
    if (!p) {
        void *c = chunk_take(cls, size, align);
        if (c) return c;
        if (size > PTRDIFF_MAX) rt_halt("out of memory");
        return rt_alloc_aligned(size ? (size_t)size : 1, (size_t)align);
    }
    if (!chunk_keep(p, cls, size)) free(p);
    return NULL;
}
#else
void *weir_rt_root_backing(void *env, void *p, uint64_t size, uint64_t align);
#endif

void *weir_rt_arena_alloc(WeirArena *a, uint64_t size, uint64_t align);
// `n` bytes 8-aligned, the runtime's own records (a drop node, a slot table's chunk).
static void *arena_bump(WeirArena *a, size_t n);
#if !defined(WEIR_RT_ARENA)

// An arena as another owner's backing: it bumps, and frees nothing before its own release.
void *weir_rt_arena_backing(void *env, void *p, uint64_t size, uint64_t align) {
    if (p) return NULL;
    return weir_rt_arena_alloc((WeirArena *)env, size, align);
}

void weir_rt_arena_init(WeirArena *a, WeirBacking backing, void *env) {
    memset(a, 0, sizeof *a);
    a->backing = backing;
    a->env = env;
}

// The size of the chunk an arena whose newest chunk is `prev` bytes (0: none) takes for `bytes`
// (header included).
static size_t chunk_size(size_t prev, size_t bytes) {
    unsigned cls = prev ? log2_floor(prev) + 1 : CHUNK_MIN_LOG;
    if (cls > CHUNK_MAX_LOG) cls = CHUNK_MAX_LOG;
    while (cls < CHUNK_MAX_LOG && ((size_t)1 << cls) < bytes) cls++;
    return ((size_t)1 << cls) < bytes ? bytes : (size_t)1 << cls;
}

// The most an arena raises its chunk alignment to (`storage.rs` `CHUNK_ALIGN_CAP`): every vector,
// cache line and `CachePadded` (128, decision 3876) fits under it. A request aligned past it
// takes a chunk of its own.
#define CHUNK_ALIGN_CAP 128

// `at` padded up to a multiple of `align` (a power of two): an arena's one padding rule, which
// `storage.rs` `pad_to` states for the interpreter. A bump pads by address, a refill the header.
static inline uintptr_t arena_pad(uintptr_t at, size_t align) {
    return (at + (uintptr_t)(align - 1)) & ~(uintptr_t)(align - 1);
}

// The chunk arena `a` bumps in: its newest chunk, unless that is a dedicated one (aligned past
// `CHUNK_ALIGN_CAP`), which sits at the head only while the arena has no other.
static inline WeirChunk *arena_bump_chunk(const WeirArena *a) {
    WeirChunk *c = a->chunks;
    return c && ((size_t)1 << c->align_log) <= CHUNK_ALIGN_CAP ? c : NULL;
}

// The alignment arena `a` takes its chunks at: its bump chunk's, 16 before it has one.
static inline size_t arena_chunk_align(const WeirArena *a) {
    WeirChunk *c = arena_bump_chunk(a);
    return c ? (size_t)1 << c->align_log : CHUNK_HDR;
}

// A full arena takes its next chunk from its backing and bumps `size` bytes aligned to `align`
// from it. The chunk is taken at the arena's chunk alignment, raised to `align` when that is more
// (up to `CHUNK_ALIGN_CAP`): a bump then pads against a base aligned at least as much as it asks,
// so where it pads, and where the arena refills, depend on the arena's requests and not on where
// its backing put its chunks; the interpreter's `owner_alloc` makes the same choices. The first
// allocation is past the header, padded to `align`, and the chunk is sized for exactly that. A
// request aligned past the cap takes a dedicated chunk of exactly its padded size at its own
// alignment, linked behind the bump chunk, which the arena keeps bumping in (as mimalloc gives
// huge alignments segments of their own); the chunk alignment and size sequence stay as they are.
__attribute__((noinline))
void *weir_rt_arena_refill_aligned(WeirArena *a, uint64_t size, uint64_t align) {
    if (size > PTRDIFF_MAX - 64 || align > PTRDIFF_MAX / 4) rt_halt("out of memory");
    if (align == 0) align = 1;
    size_t need = size ? (size_t)size : 8;
    need = (need + 7) & ~(size_t)7;
    size_t first = (size_t)arena_pad(CHUNK_HDR, (size_t)align);
    if (need > PTRDIFF_MAX - first) rt_halt("out of memory");
    if (!a->backing) rt_halt("an arena with no backing allocator");
    WeirChunk *bump = arena_bump_chunk(a);
    if (align > CHUNK_ALIGN_CAP) {
        size_t bytes = first + need;
        WeirChunk *c = (WeirChunk *)a->backing(a->env, NULL, bytes, align);
        c->size = bytes;
        c->align_log = log2_floor((size_t)align);
        WeirChunk **at = bump ? &bump->next : &a->chunks;
        c->next = *at;
        *at = c;
        return (uint8_t *)c + first;
    }
    size_t calign = arena_chunk_align(a);
    if (align > calign) calign = (size_t)align;
    size_t bytes = chunk_size(bump ? bump->size : 0, first + need);
    WeirChunk *c = (WeirChunk *)a->backing(a->env, NULL, bytes, calign);
    c->size = bytes;
    c->align_log = log2_floor(calign);
    c->next = a->chunks;
    a->chunks = c;
    uint8_t *res = (uint8_t *)c + first;
    a->cur = res + need;
    a->end = (uint8_t *)c + bytes;
    return res;
}

// `weir_rt_arena_refill_aligned` at 8, the inline bump's refill for alignments up to 8: two
// arguments, as before alignment was honoured, so its call sites in hot loops compile as they did.
__attribute__((noinline))
void *weir_rt_arena_refill(WeirArena *a, uint64_t size) {
    return weir_rt_arena_refill_aligned(a, size, 8);
}

// An arena's `alloc` of `size` bytes aligned to `align`, past what the inline bump serves (8,
// and 16 padded): a bump padded to `align` by address in the bump chunk when that chunk is
// aligned to at least `align` and has room, else `weir_rt_arena_refill_aligned`. No bytes are
// the address `ZERO_BLOCK`, no bump (the emitter's `emit_zero_block`): an empty `Buf` takes none
// of the chunk, and growing it bumps afresh, `weir_rt_arena_resize` refusing a block not in it.
void *weir_rt_arena_alloc(WeirArena *a, uint64_t size, uint64_t align) {
    if (align == 0) align = 1;
    if (size == 0) return ZERO_BLOCK(align);
    if (size <= PTRDIFF_MAX && align <= arena_chunk_align(a) && arena_bump_chunk(a)) {
        size_t need = size < 8 ? 8 : ((size_t)size + 7) & ~(size_t)7;
        uintptr_t end = (uintptr_t)a->end;
        uintptr_t p = arena_pad((uintptr_t)a->cur, (size_t)align);
        if (p <= end && need <= end - p) {
            a->cur = (uint8_t *)p + need;
            return (void *)p;
        }
    }
    return weir_rt_arena_refill_aligned(a, size, align);
}

// `resize` of an arena: its newest allocation `p` of `old` bytes grows or shrinks in place to `n`
// when its chunk has room. A block of no bytes never does: an allocation of none is the address
// `ZERO_BLOCK`, in no chunk, and `realloc_raw` bumps its growth without asking (decision 15263).
uint8_t weir_rt_arena_resize(WeirArena *a, uint8_t *p, uint64_t old, uint64_t n) {
    if (!a->chunks || old == 0 || old > PTRDIFF_MAX || n > PTRDIFF_MAX) return 0;
    size_t o = old < 8 ? 8 : ((size_t)old + 7) & ~(size_t)7;
    size_t m = n < 8 ? 8 : ((size_t)n + 7) & ~(size_t)7;
    if (p + o != a->cur || m > (size_t)(a->end - p)) return 0;
    a->cur = p + m;
    return 1;
}

// An arena's chunks go back to its backing, newest first.
void weir_rt_arena_destroy(WeirArena *a) {

    WeirChunk *c = a->chunks;
    a->cur = NULL;
    a->end = NULL;
    a->chunks = NULL;
    a->drops = NULL;
    while (c) {
        WeirChunk *next = c->next;
        a->backing(a->env, c, c->size, (uint64_t)1 << c->align_log);
        c = next;
    }
}

// Pushes a registered value on arena `a`'s drop list, the node bumped in `a`; `rc`: an `Rc`
// payload.
static void drop_node_push(WeirArena *a, int64_t kind, void *ptr, int rc) {
    WeirDropNode *node = (WeirDropNode *)arena_bump(a, sizeof(WeirDropNode));
    node->drop_fn = NULL;
    node->kind = kind;
    node->rc = rc;
    node->ptr = ptr;
    node->next = a->drops;
    a->drops = node;
}

void weir_rt_tracked_register(WeirArena *a, int64_t kind, void *ptr) {
    drop_node_push(a, kind, ptr, 0);
}

// A tracked arena's release is `weir_rt_tracked_take`, then `weir_rt_tracked_next` until it
// answers NULL, the glue of each value it yields, then `weir_rt_arena_destroy`: here, or in the
// releasing function when that glue may suspend (core.md §1.3, decision 3590).
void *weir_rt_tracked_take(WeirArena *a) {
    WeirDropNode *d = a->drops;
    a->drops = NULL;
    return d;
}

// The next value on a detached drop list `*cur` whose glue is due (its kind in `*kind`), or NULL.
void *weir_rt_tracked_next(WeirDropNode **cur, int64_t *kind) {
    while (*cur) {
        WeirDropNode *d = *cur;
        *cur = d->next;
        if (d->rc) {
            WeirRcHdr *hdr = ((WeirRcHdr *)d->ptr) - 1;
            if (hdr->glue_done) continue;
            hdr->glue_done = 1;
        } else if (!d->kind) {
            continue;
        }
        *kind = d->kind;
        return d->ptr;
    }
    return NULL;
}

void weir_rt_tracked_destroy(WeirArena *a, const void *caps, WeirGlue glue) {
    WeirDropNode *cur = (WeirDropNode *)weir_rt_tracked_take(a);
    int64_t kind;
    void *p;
    while ((p = weir_rt_tracked_next(&cur, &kind))) glue(kind, p, caps);
    weir_rt_arena_destroy(a);
}

void weir_rt_pool_init(WeirPool *p, WeirBacking backing, void *env) {
    memset(p, 0, sizeof *p);
    p->backing = backing;
    p->env = env;
}

// The backing of a header a move left behind: an allocation through it halts.
static void *pool_moved_backing(void *env, void *p, uint64_t size, uint64_t align) {
    (void)env, (void)p, (void)size, (void)align;
    rt_halt("stale pool handle");
}

// Poisons the header a move copied elsewhere (native lowering's `relocate_pool`): with no
// slots every handle checked through it is stale (`len` 0, the inlined check and
// `weir_rt_pool_free` alike), a release through it frees nothing, and an allocation halts.
void weir_rt_pool_moved(WeirPool *p) {
    memset(p, 0, sizeof *p);
    p->backing = pool_moved_backing;
}

// A node of `size` bytes aligned to `align` from the pool's backing, in a free slot (the most
// recently freed) or a fresh one, the slot table grown first when full: its handle.
int64_t weir_rt_pool_alloc(WeirPool *p, uint64_t size, uint64_t align) {
    void *obj = p->backing(p->env, NULL, size, align);
    uint32_t slot;
    if (p->free_head) {
        slot = p->free_head - 1;
        p->free_head = p->slots[slot].older;
    } else {
        if (p->len == p->cap) {
            // A handle's slot index is 32 bits: a table of 2^32 slots is full.
            if (p->cap > UINT32_MAX / 2) rt_halt("out of memory");
            uint32_t ncap = p->cap ? p->cap * 2 : 16;
            WeirPoolSlot *nslots = (WeirPoolSlot *)p->backing(
                p->env, NULL, (uint64_t)ncap * sizeof(WeirPoolSlot), _Alignof(WeirPoolSlot));
            WeirPoolSlot *old = p->slots;
            if (old) {
                memcpy(nslots, old, (size_t)p->len * sizeof(WeirPoolSlot));
                p->backing(p->env, old, (uint64_t)p->cap * sizeof(WeirPoolSlot),
                           _Alignof(WeirPoolSlot));
            }
            p->slots = nslots;
            p->cap = ncap;
        }
        slot = p->len++;
        p->slots[slot].generation = 1;
        p->slots[slot].quarantined = 0;
    }
    WeirPoolSlot *s = &p->slots[slot];
    s->ptr = obj;
    s->size = size;
    s->align = (uint32_t)align;
    s->kind = 0;
    s->older = 0;
    s->newer = 0;
    return (int64_t)(((uint64_t)slot << 32) | (uint64_t)s->generation);
}

// The live node `handle` names gets glue `kind` at the pool's release.
void weir_rt_pool_register(WeirPool *p, int64_t handle, int64_t kind) {
    uint32_t slot = (uint32_t)((uint64_t)handle >> 32);
    WeirPoolSlot *s = &p->slots[slot];
    s->kind = (uint32_t)kind;
    s->older = p->newest;
    s->newer = 0;
    if (p->newest) p->slots[p->newest - 1].newer = slot + 1;
    p->newest = slot + 1;
}

// The node `handle` names, now out of the pool (its storage still the caller's to give back,
// `weir_rt_pool_node_free`), or null when the handle is stale.
void *weir_rt_pool_free(WeirPool *p, int64_t handle) {
    uint64_t h = (uint64_t)handle;
    uint32_t slot = (uint32_t)(h >> 32);
    uint32_t gen = (uint32_t)h;
    WeirPoolSlot *s = slot < p->len ? &p->slots[slot] : NULL;
    if (!s || s->quarantined || s->generation != gen || !s->ptr) return NULL;
    void *obj = s->ptr;
    s->ptr = NULL;
    if (s->kind) {
        if (s->newer) p->slots[s->newer - 1].older = s->older;
        else p->newest = s->older;
        if (s->older) p->slots[s->older - 1].newer = s->newer;
        s->kind = 0;
    }
    s->newer = 0;
    s->older = 0;
    if (s->generation == UINT32_MAX) {
        s->quarantined = 1;
    } else {
        s->generation++;
        s->older = p->free_head;
        p->free_head = slot + 1;
    }
    return obj;
}

// A freed node's storage goes back to the pool's backing.
void weir_rt_pool_node_free(WeirPool *p, void *obj, uint64_t size, uint64_t align) {
    p->backing(p->env, obj, size, align);
}

// A block through the pool's `alloc` (a box, `Rc` cell or raw block in its region): a node no
// handle names, so it stays live until the pool's release gives it back.
void *weir_rt_pool_box(WeirPool *p, uint64_t size, uint64_t align) {
    int64_t h = weir_rt_pool_alloc(p, size, align);
    return p->slots[(uint64_t)h >> 32].ptr;
}

// A pool as another owner's backing: its `alloc`; a block freed goes back with the pool's release.
void *weir_rt_pool_backing(void *env, void *p, uint64_t size, uint64_t align) {
    return p ? NULL : weir_rt_pool_box((WeirPool *)env, size, align);
}

// The pool's backing environment: the arena (or pool, or user handler frame) its blocks come
// from. A frame through a pool's `alloc` is taken from the arena behind it by static identity,
// as every frame is (core.md R-FrameAlloc *Gap*, decision 1781).
void *weir_rt_pool_env(WeirPool *p) { return p->env; }

// A pool's release is `weir_rt_pool_take`, then `weir_rt_pool_next` until it answers NULL, the
// glue of each node it yields (the registered ones, newest first), then `weir_rt_pool_release`:
// here, or in the releasing function when that glue may suspend (decision 3590).
int64_t weir_rt_pool_take(WeirPool *p) { return p->newest; }

// The next registered live node from slot cursor `*cur` (index + 1, 0: none left), its kind in
// `*kind`, or NULL. The table is read afresh each time, as glue may grow it.
void *weir_rt_pool_next(WeirPool *p, int64_t *cur, int64_t *kind) {
    while (*cur) {
        WeirPoolSlot *s = &p->slots[*cur - 1];
        *cur = s->older;
        if (s->ptr && s->kind) {
            *kind = s->kind;
            return s->ptr;
        }
    }
    return NULL;
}

// Every live node goes back to the backing in slot order, then the slot table.
void weir_rt_pool_release(WeirPool *p) {
    for (uint32_t i = 0; i < p->len; i++) {
        WeirPoolSlot *s = &p->slots[i];
        if (s->ptr) {
            p->backing(p->env, s->ptr, s->size, s->align);
            s->ptr = NULL;
        }
    }
    if (p->slots) {
        p->backing(p->env, p->slots, (uint64_t)p->cap * sizeof(WeirPoolSlot),
                   _Alignof(WeirPoolSlot));
    }
    p->slots = NULL;
    p->len = 0;
    p->cap = 0;
    p->free_head = 0;
    p->newest = 0;
}

void weir_rt_pool_destroy(WeirPool *p, const void *caps, WeirGlue glue) {
    int64_t cur = weir_rt_pool_take(p), kind;
    void *n;
    while ((n = weir_rt_pool_next(p, &cur, &kind))) glue(kind, n, caps);
    weir_rt_pool_release(p);
}

// An `Rc` is never portable (`Index::portable`), so one thread touches its cell: no lock. An
// `Arc` cell is initialised before any other thread can see it, then counted atomically.
void *weir_rt_rc_init(void *cell) {
    WeirRcHdr *hdr = (WeirRcHdr *)cell;
    hdr->count = 1;
    hdr->glue_done = 0;
    return hdr + 1;
}

void weir_rt_rc_register(WeirArena *a, int64_t kind, void *payload) {
    drop_node_push(a, kind, payload, 1);
}

void weir_rt_rc_inc(void *payload) {
    ((WeirRcHdr *)payload - 1)->count++;
}

// Drops one handle; 1 when it was the last and the glue is due (now marked as run).
uint8_t weir_rt_rc_dec(void *payload) {
    WeirRcHdr *hdr = ((WeirRcHdr *)payload) - 1;
    uint8_t last = --hdr->count == 0 && !hdr->glue_done;
    if (last) hdr->glue_done = 1;
    return last;
}

// An `Arc` is shared across threads (decision 775). An increment is relaxed: the handle it
// copies is held, so the count cannot reach zero meanwhile. A decrement releases what its
// thread did with the payload, and the one that reaches zero acquires every earlier one before
// the glue runs: an acquire load of the count, which synchronises as Rust's `Arc` fence does
// and which TSan models (a standalone fence it does not). `glue_done` is written by that last
// decrement alone, and read by a tracked release only after every thread holding a handle was
// joined.
void weir_rt_arc_inc(void *payload) {
    __atomic_fetch_add(&((WeirRcHdr *)payload - 1)->count, 1, __ATOMIC_RELAXED);
}

uint8_t weir_rt_arc_dec(void *payload) {
    WeirRcHdr *hdr = ((WeirRcHdr *)payload) - 1;
    if (__atomic_fetch_sub(&hdr->count, 1, __ATOMIC_RELEASE) != 1) return 0;
    (void)__atomic_load_n(&hdr->count, __ATOMIC_ACQUIRE);
    if (hdr->glue_done) return 0;
    hdr->glue_done = 1;
    return 1;
}
#else
void *weir_rt_arena_refill(WeirArena *a, uint64_t size);
void *weir_rt_arena_backing(void *env, void *p, uint64_t size, uint64_t align);
#endif

// A step frame's header: every continuation is one, linked through `link` (design §10.2).
typedef struct WeirFrame {
    int32_t state;
    // Index + 1 of the SLOT_DONE entry holding this ready continuation's completion; once taken,
    // -(index + 1) of the record holding it until the continuation is driven (`held_put`); 0: none
    int32_t slot;
    struct WeirFrame *link;
} WeirFrame;
_Static_assert(offsetof(WeirFrame, link) == 8, "frame header layout");

// A `Waker`: a slot and the generation it was handed out at. Generations are unique over the
// run, so a key of another table, or of a slot since reused, matches nothing; 0 is no slot.
typedef struct WeirWaker {
    int64_t slot;
    int64_t gen;
} WeirWaker;

// SLOT_GROUP: the slot holds a group (R-Device clause 15, `weir_rt_slot_group`), not a key.
enum { SLOT_EMPTY, SLOT_NOTIFIED, SLOT_PARKED, SLOT_FREE, SLOT_INFLIGHT, SLOT_DONE, SLOT_GROUP };

// A device op in flight: its op code and operands. `a` is an `FdRef` operand's address; each
// buffer operand (`&Bytes`, `&mut Bytes`) passes its address and length, in order: (`b`, `len`),
// then (`b2`, `len2`), RENAMEAT's second path; `x`, `y` are the integer operands. `seen` is a
// real SYNC's count of the writes through its descriptor completed when it was submitted
// (`fd_sync_seen`).
typedef struct WeirPending {
    int64_t op;
    void *a, *b;
    int64_t len;
    void *b2;
    int64_t len2, x, y;
    uint64_t seen;
} WeirPending;

// Decision 4508, real backends: per descriptor number, the writes through it completed since it
// was opened (a TRUNC open counts as one) and how many of them a completed SYNC covers, those
// completed before the SYNC was submitted. A CLOSE brings the file's data to the device first
// (rt_dev.c's CLOSE with `y` set) only when some completed write is not covered, so a close right
// after a successful `sync` makes no second `fdatasync`. The simulator keeps the same rule per
// descriptor (`WeirDesc.dirty`), as the interpreter does (`OpenFile::dirty`); counting at
// submission, a write that completes while a SYNC runs stays uncovered here, so the real
// backends sync whenever the model does. An entry is reset when its descriptor's CLOSE is
// submitted, before the number can name another file.
static void *raw_grow(void *p, size_t n, size_t size);

#if !defined(WEIR_RT_SCHED)
typedef struct {
    uint64_t wrote, synced;
    int never; // opened UNSYNCED: its close owes nothing
} FdSync;
static FdSync *fd_syncs = NULL;
static int64_t nfd_syncs = 0;
static pthread_mutex_t fd_sync_lock = PTHREAD_MUTEX_INITIALIZER;

// The entry of descriptor `fd`, grown to hold it. Under `fd_sync_lock`.
static FdSync *fd_sync_at(int64_t fd) {
    if (fd >= nfd_syncs) {
        int64_t n = nfd_syncs ? nfd_syncs : 64;
        while (n <= fd) n *= 2;
        fd_syncs = (FdSync *)raw_grow(fd_syncs, (size_t)n, sizeof(FdSync));
        memset(fd_syncs + nfd_syncs, 0, (size_t)(n - nfd_syncs) * sizeof(FdSync));
        nfd_syncs = n;
    }
    return &fd_syncs[fd];
}

// At a real op's submission: a SYNC notes the writes through its descriptor completed so far.
static void fd_sync_seen(WeirPending *p) {
    if (p->op != WEIR_DEV_SYNC) return;
    int64_t fd = *(const int64_t *)p->a;
    if (fd < 0) return;
    pthread_mutex_lock(&fd_sync_lock);
    p->seen = fd_sync_at(fd)->wrote;
    pthread_mutex_unlock(&fd_sync_lock);
}

// At a real op's completion (`ok`, its result `val`): an OPENAT for writing starts its
// descriptor's counts, a WRITE_AT or SET_SIZE adds one, a SYNC covers what it saw.
static void fd_sync_done(const WeirPending *p, int64_t ok, int64_t val) {
    if (!ok) return;
    int64_t op = p->op;
    if (op == WEIR_DEV_OPENAT && (p->x & WEIR_DEV_O_WRITE) && val >= 0) {
        pthread_mutex_lock(&fd_sync_lock);
        *fd_sync_at(val) = (FdSync){(p->x & WEIR_DEV_O_TRUNC) != 0, 0, (p->x & WEIR_DEV_O_UNSYNCED) != 0};
        pthread_mutex_unlock(&fd_sync_lock);
    } else if (op == WEIR_DEV_WRITE_AT || op == WEIR_DEV_SET_SIZE || op == WEIR_DEV_SYNC) {
        int64_t fd = *(const int64_t *)p->a;
        if (fd < 0) return;
        pthread_mutex_lock(&fd_sync_lock);
        FdSync *e = fd_sync_at(fd);
        if (op != WEIR_DEV_SYNC) e->wrote++;
        else if (p->seen > e->synced) e->synced = p->seen;
        pthread_mutex_unlock(&fd_sync_lock);
    }
}

// At a real CLOSE's submission: whether descriptor `fd` holds a write no SYNC covers, and was not
// opened UNSYNCED; its entry is reset.
static int64_t fd_sync_take(int64_t fd) {
    if (fd < 0) return 0;
    pthread_mutex_lock(&fd_sync_lock);
    int64_t owes = 0;
    if (fd < nfd_syncs) {
        owes = !fd_syncs[fd].never && fd_syncs[fd].wrote != fd_syncs[fd].synced;
        fd_syncs[fd] = (FdSync){0, 0, 0};
    }
    pthread_mutex_unlock(&fd_sync_lock);
    return owes;
}
#endif

// An op's completion: tag 0 `Ok` or 1 `Err`, then the payload (the `Result` layout). `cancelled`
// is set when the op was cancelled: its continuation is cancelled, not resumed (the interpreter's
// `K::Complete` with no value).
typedef struct WeirCompletion {
    int64_t tag, val, cancelled;
} WeirCompletion;

// A `Result<T, Int>` whose `T` is a word or `Unit` (an op's completion, the root `Env`'s and
// `Stdin`'s answers) as `layout::enum_layout` lays it out: a `u8` tag, 0 `Ok` or 1 `Err`, then
// the payload word at 8 (`a_word_result_is_the_runtimes`).
typedef struct WeirResult {
    uint8_t tag;
    int64_t val;
} WeirResult;
_Static_assert(sizeof(WeirResult) == 16 && offsetof(WeirResult, val) == 8, "a word result");

// Only kernel and simulator errors need translation. A program's injected `Int` is already Weir's.
#if defined(__APPLE__)
// Darwin's name, Linux's number: the names both have that number them differently.
#define ERRNO_RENUMBERED(F)                                                                        \
    F(EDEADLK, 35) F(EAGAIN, 11) F(EINPROGRESS, 115) F(EALREADY, 114) F(ENOTSOCK, 88)               \
    F(EDESTADDRREQ, 89) F(EMSGSIZE, 90) F(EPROTOTYPE, 91) F(ENOPROTOOPT, 92)                       \
    F(EPROTONOSUPPORT, 93) F(ESOCKTNOSUPPORT, 94) F(EOPNOTSUPP, 95) F(EPFNOSUPPORT, 96)            \
    F(EAFNOSUPPORT, 97) F(EADDRINUSE, 98) F(EADDRNOTAVAIL, 99) F(ENETDOWN, 100)                    \
    F(ENETUNREACH, 101) F(ENETRESET, 102) F(ECONNABORTED, 103) F(ECONNRESET, 104)                  \
    F(ENOBUFS, 105) F(EISCONN, 106) F(ENOTCONN, 107) F(ESHUTDOWN, 108) F(ETOOMANYREFS, 109)        \
    F(ETIMEDOUT, 110) F(ECONNREFUSED, 111) F(ELOOP, 40) F(ENAMETOOLONG, 36) F(EHOSTDOWN, 112)      \
    F(EHOSTUNREACH, 113) F(ENOTEMPTY, 39) F(EUSERS, 87) F(EDQUOT, 122) F(ESTALE, 116)              \
    F(EREMOTE, 66) F(ENOLCK, 37) F(ENOSYS, 38) F(EOVERFLOW, 75) F(ECANCELED, 125) F(EIDRM, 43)     \
    F(ENOMSG, 42) F(EILSEQ, 84) F(EBADMSG, 74) F(EMULTIHOP, 72) F(ENODATA, 61) F(ENOLINK, 67)      \
    F(ENOSR, 63) F(ENOSTR, 60) F(EPROTO, 71) F(ETIME, 62) F(ENOTRECOVERABLE, 131)                  \
    F(EOWNERDEAD, 130)

static int64_t weir_errno(int64_t e) {
    if (e >= 1 && e <= 34 && e != EDEADLK) return e;
    switch (e) {
#define ERRNO_TO_LINUX(name, linux) case name: return linux;
    ERRNO_RENUMBERED(ERRNO_TO_LINUX)
#undef ERRNO_TO_LINUX
    case ENOTSUP: return 95;
    case EPROCLIM: return 11;
    case ENOATTR: return 61;
    case EQFULL: return 105;
    case EAUTH:
    case ENEEDAUTH: return 13;
    case EBADEXEC:
    case EBADARCH:
    case ESHLIBVERS:
    case EBADMACHO: return 8;
    default: return EIO;
    }
}

#else
static inline int64_t weir_errno(int64_t e) { return e; }
#endif

// The `Err` of host errno `e`, as a Weir `Result` holds it.
static inline WeirResult result_err(int64_t e) { return (WeirResult){1, weir_errno(e)}; }

#if !defined(WEIR_RT_SCHED)
// A real op's result (`ok`, then `val` its value or its host errno) as a Weir `Result` holds it.
static inline WeirResult result_of(int64_t ok, int64_t val) {
    return ok ? (WeirResult){0, val} : result_err(val);
}

// A slot's generation and state share one atomic word, `tag`: `slot_take`, `slot_new`, `slot_park`,
// `slot_wake` and the real device's `slot_submit` run without the runtime lock, so between a
// waker's generation check and its step on the state the slot could be freed, reissued and
// submitted; with one word, a stale waker's comparison or compare-and-swap fails instead of acting
// on the reissued slot. Transitions out of EMPTY, NOTIFIED and PARKED are compare-and-swaps; an
// in-flight entry's (INFLIGHT to DONE) happens under its worker's lock on the real backend
// (decision 1240), else under the runtime lock, and every other one on a slot only its taker can
// reach. The other fields are written before `tag` is stored with release and read after it is
// loaded with acquire.
typedef struct WeirSlot {
    int64_t tag; // generation << 8 | state; generation 0 when free
    WeirFrame *cont;
    // The next free slot of its shard or table, or the next in flight (index + 1); of a timer on a
    // worker, its place + 1 in its shard's `timers`, under the shard's lock.
    int64_t next_free;
    union {
        WeirPending pend;
        // A SLOT_GROUP slot's tasks not ended, `GROUP_ONE` each, with `GROUP_JOINED` set while its
        // join's continuation waits in `cont` (atomic)
        int64_t group_live;
    };
    int64_t once;   // the continuation is `once`: its in-flight op may be cancelled
    // a cancel was requested on the op (`slot_cancel`, `slot_cancel_all`); a SLOT_GROUP slot's: of
    // its tasks (`slot_group_cancel`, atomic)
    int64_t cancel;
    // Atomic: the op was submitted with the root's `Loopback`, so it is on the simulated network,
    // on the in-flight list, and the simulator completes and cancels it, whatever the process's
    // backend is (R-Device clause 11). Stored before the slot is published; a canceller may read
    // it while a worker completes the slot's op and its slot is reissued (`cancel_entry`).
    int loopback;
    // A timed park (PARK_TIMEOUT) a wake reached while in flight, or submitted under a notified
    // key (systems.md §27.6): it completes `true` whatever its timer or a cancel answers. Written
    // before the slot is published, then under the lock its completion is applied under (its
    // worker's, or the runtime lock for a listed entry).
    int woken;
    WeirCompletion done; // a `SLOT_DONE` entry's completion, until its continuation is taken
    int dev_worker;  // atomic; real backend (decision 390): the owner of an in-flight op's key, or -1
    // Atomic: the group word (`group_word`) of the task whose continuation a park or submit put
    // here, stored while the parker owns it (`weir_rt_slot_mark`), 0 for none; in the padding before
    // `dev_key`, so the slot keeps its size. The group scans read it, never the parked frame.
    int32_t group;
    int64_t dev_key; // that key on the owner's worker; -1 once applied
} WeirSlot;

static inline int64_t tag_of(int64_t gen, int64_t state) {
    return gen << 8 | state;
}

static inline int64_t tag_gen(int64_t tag) {
    return tag >> 8;
}

static inline int64_t tag_state(int64_t tag) {
    return tag & 0xff;
}

static inline int64_t slot_tag(const WeirSlot *s) {
    return __atomic_load_n(&s->tag, __ATOMIC_ACQUIRE);
}

static inline int64_t slot_state(const WeirSlot *s) {
    return tag_state(slot_tag(s));
}

static inline void slot_set(WeirSlot *s, int64_t gen, int64_t state) {
    __atomic_store_n(&s->tag, tag_of(gen, state), __ATOMIC_RELEASE);
}

// Moves `s` from `from` to `to` within generation `gen`; 0 when it is not in `from` of `gen`.
static inline int slot_cas(WeirSlot *s, int64_t gen, int64_t from, int64_t to) {
    int64_t expect = tag_of(gen, from);
    return __atomic_compare_exchange_n(&s->tag, &expect, tag_of(gen, to), 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}

struct WeirSlotsRt;

// A timer in flight, of slot `idx` at generation `gen`, due at `at` on the monotonic clock.
typedef struct WeirDue {
    int64_t at, idx, gen;
} WeirDue;

// One thread's part of a table (decision 601). Its ready queue is the owner's, which other threads
// steal from under `lock`; `running` counts what the owner took and has not finished, raised only
// under `lock`, so a read of every shard whose `changes` its lock then finds unmoved is a
// consistent "none ready and none running" (`table_quiet`). An idle owner (waiting in `slot_next`)
// takes its own first ready continuation next, so only the ones past it are stealable. `hand` and
// the free list are the owner's alone.
typedef struct WeirShard {
    pthread_mutex_t lock;
    // The ready queue: a ring of `ring_cap` entries (a power of two; 0 before the first push), the
    // oldest at `ring_head`, `q_len` of them, under `lock`, so a stealer's batch is a copy of
    // contiguous words rather than a walk of the frames' links (decision 1743).
    WeirFrame **ring;
    uint64_t ring_cap;
    uint64_t ring_head;
    int64_t q_len;   // atomic; written under `lock`
    int64_t running; // atomic; raised under `lock`
    int64_t changes; // atomic; raised under `lock` after each change of the two above under it
    int64_t idle;    // atomic
    int owned;       // under the runtime lock: a live thread uses it
    WeirFrame *hand;
    int64_t free_head; // index + 1; 0: none
    int64_t free_len;
    // The in-flight count read with the owner's last `slot_next` answer of "none" on a threaded
    // `par`, which its next `slot_inflight` answers (decision 1740); -1 when none is pending
    int64_t none_inflight;
    // The serialised thread whose answer that is (decision 2540: they share the shard); null off one
    WeirSerial *none_by;
    struct WeirSlotsRt *rt;
    int64_t idx; // the shard's bit in its table's `nonempty` and `napping`, when below `SHARD_BITS`
    // atomic: where the owner's nap is (R-Nap): `NAP_NONE`, `NAP_OPEN`, or what it was chosen for and
    // has not taken up yet. Only its owner writes it but from `NAP_OPEN` (`nap_claim`).
    uint64_t choice;
    // The owner's alone: a choice it took up and has not spent (`duty_end`), 0 for none. A reaper's
    // stays from its `slot_reap` to its next `slot_next` or `slot_reap` (decision 11705).
    uint64_t duty;
    // The deadlines of the owner's timers of this table that are in flight on its device worker, a
    // binary heap, under the shard's lock; `due_at` (atomic) the first of them, 0 for none. So that
    // another thread completes one whose owner computes past it (`timers_take`).
    WeirDue *timers;
    int64_t ntimers, timer_cap;
    struct WeirShard *next_timed; // on the table's `timed`, from its first timer on
    int64_t due_at;
    // The owner's: the `due_at` it last made sure somebody looks for (`timers_told`), -1 for none.
    int64_t due_seen;
    int32_t holders; // atomic: the choices that name this shard, given and not spent (`choice_held`)
    // atomic: how many more lone continuations the owner pushes wake a sleeper though one watches,
    // since a thief took one of its own from behind a running task (`lone_watched`)
    int32_t late;
    int nap_worker; // atomic: a napping owner's device worker, which a wake writes to
    struct WeirShard *next; // atomic: shards are prepended under the runtime lock, freed by `slot_drop`
    // The label the continuations this thread puts into the table take (`slot_label`), set to a
    // taken continuation's own by `slot_take` and `slot_take_parked` (systems.md §21.12)
    int64_t label;
    // How many continuations the owner takes before the device has a turn (`device_turn`), from
    // `TURN_TAKES` whenever it finds the table quiet, pumps its device worker or had one. Once
    // serialised threads give way (`open`), 0 at a turn and one less at each taken, so that each
    // `slot_next` asks; `gave` is what it was when one gave way last, 1 for none since the turn.
    // On the simulator a turn is due by `yields`, how many tasks the owner put back since the last,
    // and `due` is 0 but between two `slot_next`s. The owner's alone (serialised threads share
    // them, one at a time).
    int32_t due;
    int32_t open;
    int32_t gave;
    int32_t yields;
    // The shard the owner looks at from one device turn to the next, and the place of its oldest
    // continuation when it began to, where it had one, `seen_one` (`take_held`).
    struct WeirShard *watched;
    uint64_t seen;
    int seen_one;
} WeirShard;

// What `WeirShard.late` counts down from. Few: a wake takes its caller longer than a thief's grace
// where system calls are slow, so that a thief takes the next one too, and the count starts again.
enum { LATE_PUSHES = 2 };

// How many continuations in a row a thread takes before the device has a turn (the interpreter's
// `TURN_TAKES`): tokio's number, prime so that no executor's own round falls in step with it.
enum { TURN_TAKES = 61 };

// A stealer finds non-empty shards through a bitmap, a bit per shard set while its queue holds a
// continuation, so a search costs a few loads however many threads share the table (the blocking
// HTTP server runs 256). Shards past it, newest first in the list, are scanned one by one.
enum { SHARD_BITS = 1024, SHARD_WORDS = SHARD_BITS / 64 };

// Chunk `c` holds the slots from index `chunk_base(c)` on, as many as all before it (8 for the
// first two): slots never move, and a chunk is allocated where the doubling array grew.
enum { SLOT_CHUNKS = 48 };

static inline int64_t chunk_base(int c) {
    return c == 0 ? 0 : (int64_t)8 << (c - 1);
}

// A table's runtime state, `WEIR_SLOTS_STATE` bytes (src/layout.rs `SLOTS_STATE`) through the
// table's backing pair, taken at `slots[c]()` (`weir_rt_slots_init`) and given back at
// `slot_drop`, as is each chunk of its slot array (`slot_grow`; R-FrameAlloc clause 1). `len` and
// the chunk pointers grow under the runtime lock and are read without it; `parked` and `reaped`
// are atomic; the in-flight list and the `sleeping` list stay under the runtime lock, but for the
// list's head, stored atomically so `quiet_notify` may read it without the lock.
typedef struct WeirSlotsRt {
    int64_t id; // unique over the run: a thread's cached shard of a dropped table matches no table
    WeirSlot *chunk[SLOT_CHUNKS];
    int64_t len;      // atomic
    int64_t inflight; // atomic
    int32_t sleepers; // atomic: threads blocked in `slot_next` on this table
    // atomic: those of them that wait under the runtime lock, on the `sleeping` list (`block_on`),
    // so a wake must hold it (`next_notify`)
    int32_t locked_sleepers;
    // atomic, both: how many batches a steal took off a shard, and how many it queued on its own
    // (`shard_steal`). A look that reads another count after it than before it may have missed one.
    uint32_t batches_off;
    uint32_t batches_on;
    WeirWaiter *sleeping; // under the runtime lock: those not yet chosen, newest first
    WeirShard *shards; // atomic
    int32_t nshards;   // under the runtime lock
    // atomic: 1 while a sleeper looks again at the latest `WATCH_NS` from now, for the lone
    // continuations no push wakes a sleeper for (`lone_watched`)
    int32_t watch;
    uint64_t nonempty[SHARD_WORDS]; // atomic; a bit changes under its shard's lock
    // atomic: a bit per shard whose owner naps in `slot_next` without the runtime lock and has not
    // been chosen (`next_nap`, decision 1240)
    uint64_t napping[SHARD_WORDS];
    WeirShard *by_idx[SHARD_BITS];  // atomic
    int64_t parked; // atomic
    int64_t free_head; // index + 1; 0: none. Shards' surplus free slots, under the runtime lock
    int64_t inflight_head; // index + 1; 0: none. Written under the runtime lock (atomic)
    int64_t inflight_tail; // index + 1; 0: none
    int64_t reaped; // atomic: completions applied to in-flight entries, listed too (decision 3710)
    // atomic: 1 once `slot_cancel_all` ran on the table, until `slot_drop`: a `sys_run_in` that
    // starts after it answers `None` (R-Sys clause 7)
    int32_t cancel_all;
    int32_t blocking;   // atomic: calls in `sys_run_in` on the table
    // atomic: when a sleeper looks again for timers whose owners compute past them, 0 for never, and
    // `KEEP_TOLD` while one that was chosen for that is on its way (`timers_told`)
    int64_t keep_at;
    int64_t cancel_fd1; // atomic: the eventfd a cancel request writes, + 1; 0 until a real `sys_run_in`
    // Labels (`slot_label`): the continuations the table holds whose label is not 0, by frame,
    // and the labels `slot_kill` ended, under the runtime lock; `nlabelled` is atomic, so a table
    // that never labels (every executor but `std::sim`'s worlds) takes no lock for them.
    struct WeirLabelled *labelled;
    int32_t nlabelled, labelled_cap;
    // atomic: the shards that ever had a timer in flight, the newest first (`next_timed`)
    WeirShard *timed;
    int64_t *killed;
    int32_t nkilled, killed_cap;
    // Under the runtime lock, on the simulated device: the timers that ended one after another, no
    // other entry of the table between them, and whether a `slot_reap` gave way since the last
    // (the interpreter's `Timers`).
    int32_t timers_ended, timers_gave;
    struct WeirSlotsRt *live_next;
    struct WeirCrew *crew; // atomic: the workers of its executor that have no thread yet, or null
} WeirSlotsRt;

// A continuation of a table and its label.
typedef struct WeirLabelled {
    WeirFrame *k;
    int64_t label;
} WeirLabelled;

// `Slots[T, k]`, laid out as `weir.slots` in the lowering, which sets the backing pair its
// state, slot array and task frames come from (null: the root `Alloc`, whose table storage is
// `weir_rt_root_backing`'s and whose task frames are heap frames) and calls `weir_rt_slots_init`.
// In-flight entries form a list through `next_free`, in submission order. The simulator keeps
// that list; the real backend (decision 390) keeps the count, and lists only the `Loopback`
// entries and the ops that reached no worker (decision 576), so one table may mix them with ops
// on a worker's ring.
typedef struct WeirSlots {
    WeirSlotsRt *rt; // atomic
    // The backing pair (R-FrameAlloc clause 1); a null `backing` is the root `Alloc`.
    WeirBacking backing;
    void *env;
} WeirSlots;
_Static_assert(sizeof(WeirSlots) == 24, "slots layout (src/layout.rs `SLOTS`)");
_Static_assert(sizeof(WeirSlotsRt) == 9024 && _Alignof(WeirSlotsRt) <= 8,
               "slots state layout (src/layout.rs `SLOTS_STATE`)");
_Static_assert(sizeof(WeirSlot) == 160 && _Alignof(WeirSlot) <= 8, "slot layout (src/layout.rs `SLOT_BYTES`)");
enum { WEIR_SLOTS_STATE = 9024, WEIR_SLOTS_ALIGN = 8 };

// The last answer of `slot_until_at`: its table's id, 0 since a list changed, the number of the wait
// among those with a deadline and its index + 1. Under the runtime lock.
static struct {
    int64_t table, n, at;
} timed_last;

// How many waits have a deadline of the table whose id is `table`, which each change of its list keeps
// right. Under the runtime lock.
static struct {
    int64_t table, n;
} timed_count;
static int slot_timed(const WeirSlot *s);

// A block of `size` bytes through table `t`'s backing pair, or `p` given back through it: the
// table's storage (src/layout.rs `SLOTS_STATE`, `slot_chunk`). A user handler's trampoline runs
// its clause, so the runtime lock is never held across it.
static void *slots_backing(const WeirSlots *t, void *p, uint64_t size) {
    WeirBacking b = t->backing ? t->backing : weir_rt_root_backing;
    return b(t->env, p, size, WEIR_SLOTS_ALIGN);
}

static int64_t slot_gen = 0; // atomic
static int64_t table_ids = 0;
static WeirSlotsRt *live_tables = NULL; // under the runtime lock

// Changes that can let a waiting `slot_next` go on (a readied continuation, a finished one), per
// thread, so the hot path writes no shared line; `par_sequential` sums them under the lock.
typedef struct WeirProgress {
    int64_t n; // atomic; written by its thread only
    struct WeirProgress *next;
} WeirProgress;

static WeirProgress main_progress = {0, NULL};
static WeirProgress *progress_list = &main_progress; // under the runtime lock
static int64_t progress_retired = 0; // under the runtime lock: ended threads' counts
static _Thread_local WeirProgress *my_progress = &main_progress;

static void progress_bump(void) {
    __atomic_store_n(&my_progress->n, my_progress->n + 1, __ATOMIC_RELAXED);
}

static int64_t progress_total(void) {
    rt_enter();
    int64_t n = progress_retired;
    for (WeirProgress *p = progress_list; p; p = p->next) n += __atomic_load_n(&p->n, __ATOMIC_RELAXED);
    rt_leave();
    return n;
}

#endif

static void *arena_bump(WeirArena *a, size_t n) {
    if (n > PTRDIFF_MAX) rt_halt("out of memory");
    n = (n + 7) & ~(size_t)7;
    if (a->cur && (size_t)(a->end - a->cur) >= n) {
        void *p = a->cur;
        a->cur += n;
        return p;
    }
    return weir_rt_arena_refill(a, n);
}

#if !defined(WEIR_RT_SCHED)
static inline WeirSlot *slot_at(WeirSlotsRt *rt, int64_t i) {
    int c = i < 8 ? 0 : 64 - __builtin_clzll((uint64_t)i >> 3);
    return &__atomic_load_n(&rt->chunk[c], __ATOMIC_ACQUIRE)[i - chunk_base(c)];
}

static inline WeirShard *shard_next(const WeirShard *s) {
    return __atomic_load_n(&s->next, __ATOMIC_ACQUIRE);
}

static inline WeirShard *shards_of(WeirSlotsRt *rt) {
    return __atomic_load_n(&rt->shards, __ATOMIC_ACQUIRE);
}

// `slots[c]()`: table `t`'s runtime state, through its backing pair (`slots_backing`).
void weir_rt_slots_init(WeirSlots *t) {
    WeirSlotsRt *rt = (WeirSlotsRt *)slots_backing(t, NULL, WEIR_SLOTS_STATE);
    memset(rt, 0, sizeof(WeirSlotsRt));
    rt_enter();
    rt->id = ++table_ids;
    rt->live_next = live_tables;
    live_tables = rt;
    rt_leave();
    __atomic_store_n(&t->rt, rt, __ATOMIC_RELEASE);
}

__attribute__((noinline, cold)) static void rt_gone(void) {
    rt_halt("a `Slots` table used after `slot_drop`");
}

static inline WeirSlotsRt *rt_of(WeirSlots *t) {
    WeirSlotsRt *rt = __atomic_load_n(&t->rt, __ATOMIC_ACQUIRE);
    if (__builtin_expect(rt == NULL, 0)) rt_gone();
    return rt;
}

// This thread's shards, by table and table id.
typedef struct WeirShardRef {
    WeirSlotsRt *rt;
    int64_t id;
    WeirShard *sh;
} WeirShardRef;

static _Thread_local WeirShardRef *my_shards = NULL;
static _Thread_local int64_t my_shards_len = 0;
// The last shard this thread used: every slot built-in of a scheduler loop names one table.
static _Thread_local WeirShardRef my_last = {NULL, 0, NULL};

// Takes an unowned shard of `rt` (an ended thread's, with its free slots and anything still
// queued) or a fresh one, and caches it for this thread. Under `--sequential-par` every thread
// takes the table's one shard: its queue is the interpreter's one ready queue, so a thread waiting
// in `slot_next` can go on whenever a continuation is ready, whoever readied it.
static WeirShard *shard_claim(WeirSlotsRt *rt) {
    rt_enter();
    WeirShard *sh = shards_of(rt);
    while (sh && sh->owned && par_threads) sh = shard_next(sh);
    if (!sh) {
        sh = (WeirShard *)calloc(1, sizeof(WeirShard));
        if (!sh) abort();
        // Adaptive, as the runtime lock is: a shard's lock is held for a pop or a batch move, so
        // a thread that meets it held spins briefly rather than sleeping on every collision
        // (decision 1741: a stealer's walk met the owner's pops with a futex wait and a wake).
        // Darwin's nearest is the first-fit policy (`RT_SPIN_MUTEX_INITIALIZER`).
        pthread_mutexattr_t attr;
        pthread_mutexattr_init(&attr);
#if defined(__APPLE__)
        pthread_mutexattr_setpolicy_np(&attr, PTHREAD_MUTEX_POLICY_FIRSTFIT_NP);
#else
        pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_ADAPTIVE_NP);
#endif
        pthread_mutex_init(&sh->lock, &attr);
        pthread_mutexattr_destroy(&attr);
        sh->rt = rt;
        // Once: serialised threads count one row on the shard they share.
        sh->due = dev_real ? TURN_TAKES : 0;
        sh->idx = rt->nshards++;
        if (sh->idx < SHARD_BITS) __atomic_store_n(&rt->by_idx[sh->idx], sh, __ATOMIC_RELEASE);
        sh->next = rt->shards;
        __atomic_store_n(&rt->shards, sh, __ATOMIC_RELEASE);
    }
    sh->owned = 1;
    sh->none_inflight = -1;
    int64_t j = 0;
    while (j < my_shards_len && my_shards[j].rt != rt) j++;
    if (j == my_shards_len) {
        // Plain `realloc`: harness state, not a program allocation.
        my_shards = (WeirShardRef *)realloc(my_shards, (size_t)(my_shards_len + 1) * sizeof(WeirShardRef));
        if (!my_shards) abort();
        my_shards_len++;
    }
    my_shards[j] = (WeirShardRef){rt, rt->id, sh};
    rt_leave();
    return sh;
}

__attribute__((noinline)) static WeirShard *my_shard_slow(WeirSlotsRt *rt) {
    WeirShard *sh = NULL;
    for (int64_t j = 0; j < my_shards_len && !sh; j++) {
        if (my_shards[j].rt == rt && my_shards[j].id == rt->id) sh = my_shards[j].sh;
    }
    if (!sh) sh = shard_claim(rt);
    my_last = (WeirShardRef){rt, rt->id, sh};
    return sh;
}

static inline WeirShard *my_shard(WeirSlotsRt *rt) {
    if (__builtin_expect(my_last.rt == rt && my_last.id == rt->id, 1)) return my_last.sh;
    return my_shard_slow(rt);
}

static void duty_end(WeirSlotsRt *rt, WeirShard *me);

// At a thread's end: its shards of live tables become claimable.
static void shards_release(void) {
    rt_enter();
    for (int64_t j = 0; j < my_shards_len; j++) {
        for (WeirSlotsRt *rt = live_tables; rt; rt = rt->live_next) {
            if (rt != my_shards[j].rt || rt->id != my_shards[j].id) continue;
            WeirShard *sh = my_shards[j].sh;
            if (sh->duty) duty_end(rt, sh);
            sh->owned = 0;
        }
    }
    rt_leave();
    free(my_shards);
    my_shards = NULL;
    my_shards_len = 0;
    my_last = (WeirShardRef){NULL, 0, NULL};
}

static inline int64_t shard_len(const WeirShard *s) {
    return __atomic_load_n(&s->q_len, __ATOMIC_SEQ_CST);
}

// Whether `s` holds a continuation another thread may take: any but an idle owner's next one. An
// owner is idle only while it has none in hand (`shard_pop`, `shard_steal`).
static inline int shard_stealable(const WeirShard *s) {
    // The length first: an owner's pop lowers `idle` before it.
    int64_t n = shard_len(s);
    return n > __atomic_load_n(&s->idle, __ATOMIC_SEQ_CST);
}

// Last in a change of `s`'s queue or count under its lock, released: `table_quiet` acquires it.
static inline void shard_changed(WeirShard *s) {
    __atomic_store_n(&s->changes, s->changes + 1, __ATOMIC_RELEASE);
}

// None ready and none running at one instant, holding one shard lock at a time (ThreadSanitizer's
// deadlock detector hangs a thread holding over 128, and `Blocking` has 256 shards). A lock-free
// pass reads each shard's `changes` (acquire) before its queue and count; a locked pass then finds
// the same sum only if no shard changed under its lock between its two reads (a count falls
// without it only), so the first pass's views held together between the passes; a shard made
// meanwhile adds to the second sum alone. Running counts are summed: a `slot_done` may take one
// off another thread's shard (decision 890), so a shard may sit below zero while another holds the
// count its own done would have taken. `inflight` (when given) receives the in-flight count read
// between the passes: a completion readies its continuation under a shard lock before it counts
// the entry out of flight, so "none ready, none running and none in flight" read this way is never
// a torn view of one in between.
static int table_quiet(WeirSlotsRt *rt, int64_t *inflight) {
    for (;;) {
        int64_t running = 0, changes = 0;
        for (WeirShard *s = shards_of(rt); s; s = shard_next(s)) {
            changes += __atomic_load_n(&s->changes, __ATOMIC_ACQUIRE);
            if (shard_len(s) > 0) return 0;
            running += __atomic_load_n(&s->running, __ATOMIC_SEQ_CST);
        }
        if (running > 0) return 0;
        int64_t n = __atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST);
        for (WeirShard *s = shards_of(rt); s; s = shard_next(s)) {
            pthread_mutex_lock(&s->lock);
            changes -= s->changes;
            pthread_mutex_unlock(&s->lock);
        }
        if (changes == 0) {
            if (inflight) *inflight = n;
            return 1;
        }
    }
}

// `sh`'s ring grown to hold `need` continuations, under its lock: doubled in place (`realloc`,
// which remaps a large one), each entry's place the same number; one whose index changes goes
// past the old end. Plain `realloc`: runtime state, not a program allocation.
__attribute__((noinline, cold)) static void ring_grow(WeirShard *sh, uint64_t need) {
    uint64_t old = sh->ring_cap, cap = old ? old * 2 : 64;
    while (cap < need) cap *= 2;
    WeirFrame **r = (WeirFrame **)realloc(sh->ring, cap * sizeof *r);
    if (!r) abort();
    for (uint64_t at = sh->ring_head, end = at + (uint64_t)sh->q_len; at != end; at++) {
        if ((at & (cap - 1)) != (at & (old - 1))) r[at & (cap - 1)] = r[at & (old - 1)];
    }
    sh->ring = r;
    sh->ring_cap = cap;
}

// Room for `n` more continuations on `sh`'s ring, under its lock.
static inline void ring_reserve(WeirShard *sh, int64_t n) {
    uint64_t need = (uint64_t)(sh->q_len + n);
    if (__builtin_expect(need > sh->ring_cap, 0)) ring_grow(sh, need);
}

// The `i`th oldest continuation on `sh`'s ring.
static inline WeirFrame **ring_at(WeirShard *sh, int64_t i) {
    return &sh->ring[(sh->ring_head + (uint64_t)i) & (sh->ring_cap - 1)];
}

// A choice (docs/state-machines.md R-Choice): what a sleeper was woken for, one word that has one
// owner from `next_choose` until it is spent. It names a shard by its index (`CHOICE_SHARD`), or is
// for whatever a look finds (`CHOICE_ANY`), or tells that the table went quiet (`CHOICE_QUIET`), for
// which nobody owes anything.
#define CHOICE_SHARD ((uint64_t)1 << 63)
// A napping thread's word (`WeirShard.choice`) is one of those, or: it does not nap, or it does and
// may be chosen.
enum { NAP_NONE = 0, NAP_OPEN = 4 };
enum { CHOICE_ANY = 1, CHOICE_QUIET = 2 };

static inline uint64_t choice_of(const WeirShard *s) { return CHOICE_SHARD | (uint64_t)s->idx; }

// The shard a `CHOICE_SHARD` names.
static WeirShard *choice_shard(WeirSlotsRt *rt, uint64_t choice) {
    int64_t idx = (int64_t)(choice & ~CHOICE_SHARD);
    WeirShard *s = idx < SHARD_BITS ? __atomic_load_n(&rt->by_idx[idx], __ATOMIC_ACQUIRE) : shards_of(rt);
    while (s->idx != idx) s = shard_next(s);
    return s;
}

// One more (`d` 1) or one fewer (-1) that holds `choice`: how many hold one for that shard now, 0
// for a choice that names none.
static inline int32_t choice_held(WeirSlotsRt *rt, uint64_t choice, int32_t d) {
    return choice & CHOICE_SHARD ? __atomic_add_fetch(&choice_shard(rt, choice)->holders, d, __ATOMIC_SEQ_CST) : 0;
}

// Two choices as one: for either's shard where that is one, else for anything.
static inline uint64_t choice_join(uint64_t a, uint64_t b) {
    if (!a || a == CHOICE_QUIET) return b ? b : a;
    return !b || b == CHOICE_QUIET || a == b ? a : CHOICE_ANY;
}

// Two that were held have become `choice_join` of them, which one holds.
static inline void choice_joined(WeirSlotsRt *rt, uint64_t a, uint64_t b) {
    uint64_t both = choice_join(a, b);
    if (a != both || a == b) choice_held(rt, a, -1);
    if (b != both) choice_held(rt, b, -1);
}

// `shard_push` with the shard's lock held.
static int64_t shard_put(WeirShard *sh, WeirFrame *k, int32_t slot) {
    if (slot || k->slot > 0) k->slot = slot;
    int64_t was = sh->q_len;
    ring_reserve(sh, 1);
    *ring_at(sh, was) = k;
    __atomic_store_n(&sh->q_len, was + 1, __ATOMIC_SEQ_CST);
    shard_changed(sh);
    if (was == 0 && sh->idx < SHARD_BITS) {
        __atomic_or_fetch(&sh->rt->nonempty[sh->idx / 64], (uint64_t)1 << (sh->idx % 64), __ATOMIC_SEQ_CST);
    }
    return was;
}

// Queues `k` at the tail of `sh`, with its completion entry `slot` (index + 1; 0: none), under the
// shard's lock; the count of continuations queued before it. A continuation queued again with no
// entry keeps the completion it holds (`slot` negative, `held_put`).
static int64_t shard_push(WeirShard *sh, WeirFrame *k, int32_t slot) {
    pthread_mutex_lock(&sh->lock);
    int64_t was = shard_put(sh, k, slot);
    pthread_mutex_unlock(&sh->lock);
    progress_bump();
    return was;
}

static int next_choose(WeirSlotsRt *rt, const WeirShard *self, WeirFrame *k, uint64_t choice);

// The branches of a `par` that are workers of one table (src/syntax/expr.rs `is_worker`), started as there is
// work. The first runs, and another once a thread that works there would else leave something waiting
// (`hire`). A worker that never starts is one that began as the table went quiet, and found nothing.
//
// What waits needs a thread that sleeps, or one that is coming, or no more workers. A push that finds no
// sleeper queues first and then hires (`ready_push`), which reads `coming` under the runtime lock; a thread
// that came counts itself out under that lock and then owes a look at every shard, as one chosen for
// `CHOICE_ANY` does (`duty_end`), whose last step is to hire again. So where a push hires nobody as one is
// coming, that one sees what it pushed. A timer whose owner goes on with a task hires too (`timers_told`).
// Under the runtime lock but for what it is made with.
typedef struct WeirCrew {
    WeirSlotsRt *rt; // the table, once the first branch asked it for work
    int64_t next, width; // the next branch to begin, and how many there are
    int64_t coming; // threads that started and have not asked for work yet
    // Threads started or refused, and those that ended or never were: the join is over at twice the
    // branches begun.
    int64_t ended;
    uint8_t over;  // its first branch ended, whose thread waits for the others
    uint8_t inner; // another `par` is around it
    struct WeirBranch *branches; // each and its thread (null: refused) written as it begins
    struct WeirThread **threads;
    int8_t (*branch)(void *env, int64_t index, void *frame, uint8_t first, void **unw);
    void *env;
    unsigned char *frames;
    int64_t stride;
    WeirLooks looks;
} WeirCrew;

// The crew this thread works in, until its first `slot_next`.
static _Thread_local WeirCrew *crew_me = NULL;

static void hire_one(WeirSlotsRt *rt, int64_t n);

// This thread leaves `n` continuations of `rt` that no sleeper was told of: starts a worker, unless so many
// are coming.
static inline void hire(WeirSlotsRt *rt, int64_t n) {
    if (__builtin_expect(__atomic_load_n(&rt->crew, __ATOMIC_SEQ_CST) != NULL, 0)) hire_one(rt, n);
}

// Whether a thread sleeps in `rt` that has to be told of what the caller published (`next_notify`).
static inline int next_sleepers(WeirSlotsRt *rt) {
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    return __atomic_load_n(&rt->sleepers, __ATOMIC_SEQ_CST) != 0;
}

// Chooses threads blocked in `slot_next` or `slot_reap` on `rt` to look for work: one, or all when
// the table may be quiet. A chosen thread is not chosen again until it has looked, so
// successive pushes reach different sleepers, and nothing else wakes a sleeper, so a push costs one
// wake, not one per thread. The fence pairs with a sleeper's increment of `sleepers`: either
// the scan it makes before sleeping sees what the caller published, or the caller finds it. A
// napping thread (`next_nap`, `reap_nap`) opens its word and sets its bit before it scans, and is
// chosen by its word, with no lock (`nap_claim`). One on the list holds the runtime lock from before
// its scan until it waits (`locked_sleepers`), so the caller takes that lock too, and waits for it to
// sleep. `self` is the caller's own shard, whose bit it skips (it naps while its pump readies continuations), or
// null. The chosen one has `choice` from here on, or each has, for `CHOICE_QUIET`. With `k` it is
// handed `k`: queued on its shard, which it takes next as its own (decision 1740), before it is
// woken, and `k` is what it is chosen for. 1 when one was chosen, else 0. With no sleeper to
// choose the choice is void: each thread that sleeps later looks first. One that is not told of a `k` to come
// is told as that is queued.
static inline int next_notify(WeirSlotsRt *rt, const WeirShard *self, WeirFrame *k, uint64_t choice) {
    if (next_sleepers(rt) && next_choose(rt, self, k, choice)) return 1;
    if (choice != CHOICE_QUIET && !k) hire(rt, 1);
    return 0;
}

// Chooses the napping owner of `s` for `choice`, if nobody has: whether it did. The one place where
// another thread writes the word, so a nap has one choice at a time, and it is that nap's.
static int nap_claim(WeirShard *s, uint64_t choice) {
    uint64_t open = NAP_OPEN;
    if (!__atomic_compare_exchange_n(&s->choice, &open, choice, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) return 0;
    // Late is safe: one that spends it before this passes on too much, never too little.
    choice_held(s->rt, choice, 1);
    return 1;
}

// `nap_claim`, handing it `k`, for which it is chosen: under its shard's lock, which who takes up the
// choice takes before it says that `k` is not there (`choice_waits`).
static int nap_hand(WeirShard *s, WeirFrame *k) {
    pthread_mutex_lock(&s->lock);
    int mine = nap_claim(s, choice_of(s));
    if (mine) shard_put(s, k, 0);
    pthread_mutex_unlock(&s->lock);
    if (mine) progress_bump();
    return mine;
}

static int next_choose(WeirSlotsRt *rt, const WeirShard *self, WeirFrame *k, uint64_t choice) {
    int all = choice == CHOICE_QUIET;
    for (int i = 0; i < SHARD_WORDS; i++) {
        uint64_t bits = __atomic_load_n(&rt->napping[i], __ATOMIC_SEQ_CST);
        while (bits) {
            int64_t idx = i * 64 + __builtin_ctzll(bits);
            bits &= bits - 1;
            if (self && idx == self->idx) continue;
            // Another chose it, or its owner stopped napping: not this caller's to wake.
            WeirShard *s = __atomic_load_n(&rt->by_idx[idx], __ATOMIC_ACQUIRE);
            if (!(k ? nap_hand(s, k) : nap_claim(s, choice))) continue;
            weir_dev_wake(__atomic_load_n(&s->nap_worker, __ATOMIC_RELAXED));
            if (all) continue;
            return 1;
        }
    }
    if (__atomic_load_n(&rt->locked_sleepers, __ATOMIC_SEQ_CST) == 0) return 0;
    int chosen = 0;
    rt_enter();
    for (WeirWaiter *w = rt->sleeping, *n; w; w = n) {
        n = w->snext;
        if (w == my_waiter || (k && w->kind != WAIT_NEXT)) continue; // a reaper takes no hand-off
        if (!all && w->kind != WAIT_NEXT) {
            // A single choice goes to a thread waiting in `slot_next`, which scans every shard; a
            // reaper (`reap_sleeps`) only when none waits there (decision 11705).
            WeirWaiter *next = w;
            while (next && (next == my_waiter || next->kind != WAIT_NEXT)) next = next->snext;
            if (next) w = next;
        }
        side_unlink(w);
        if (k) {
            shard_push((WeirShard *)w->p, k, 0);
            choice = choice_of((WeirShard *)w->p);
        }
        choice_held(rt, choice, 1);
        __atomic_store_n(&w->choice, choice, __ATOMIC_SEQ_CST);
        waiter_wake(w);
        chosen = 1;
        if (!all) break;
    }
    rt_leave();
    return chosen;
}

// Threads in `slot_reap`'s wait (atomic): a pump that applied completions without the runtime lock
// wakes the registry only when one may be waiting on them (`dev_apply_batch`), and so does who
// leaves a table quiet on the simulated device (`quiet_notify`).
static int64_t reap_waiters = 0;
// The lock-free pass of `table_quiet`, by the last thread to finish (a `slot_done`, a failed
// steal): it wakes every sleeper, each of which checks for itself and answers "none", unless ops
// are in flight and none is listed (decision 1740): each then waits on a worker's ring, whose
// owner's pump readies its continuation with no reap, and that push wakes a sleeper, so the
// sleepers wait for a push or the table going idle. A listed entry (every simulated op, a
// `Loopback` one, one that reached no worker) completes only in a `slot_reap`, which the
// finisher need not make: a failed steal ends inside a `slot_next` whose caller may have read
// `slot_inflight` before it and leave on its "none", and a sleeper left asleep then waited for
// good while the interpreter answers it "none" (decision 11523). The caller's own shard is read
// first: a worker with a batch still queued (decision 1741) then touches no line another owner
// writes at every pop.
static void quiet_notify(WeirSlotsRt *rt, const WeirShard *self) {
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    if (self && shard_len(self) > 0) return;
    int64_t running = 0;
    for (WeirShard *s = shards_of(rt); s; s = shard_next(s)) {
        if (shard_len(s) > 0) return;
        running += __atomic_load_n(&s->running, __ATOMIC_SEQ_CST);
    }
    if (running > 0) return;
    int64_t inflight = __atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST);
    // Invariant: a table gone quiet wakes every `slot_next` sleeper unless each op in flight is on a ring.
    if (inflight == 0 || __atomic_load_n(&rt->inflight_head, __ATOMIC_SEQ_CST)) next_notify(rt, self, NULL, CHOICE_QUIET);
    // On the simulated device a reaper may have waited for that (`listed_ready`).
    if (!dev_real && inflight && __atomic_load_n(&reap_waiters, __ATOMIC_SEQ_CST) > 0) {
        rt_enter();
        rt_wake();
        rt_leave();
    }
}

// How long past its deadline a timer is left to its owner, which applies it as soon as it waits; then
// any thread with nothing to run completes it (`timers_take`).
enum { DUE_NS = 50000, KEEP_TOLD = 1 };

static inline void due_place(WeirSlotsRt *rt, WeirShard *sh, int64_t i, WeirDue d) {
    sh->timers[i] = d;
    slot_at(rt, d.idx)->next_free = i + 1;
}

// Restores the heap's order about place `i`, to which `d` goes. Under the shard's lock.
static void due_sift(WeirSlotsRt *rt, WeirShard *sh, int64_t i, WeirDue d) {
    while (i > 0 && d.at < sh->timers[(i - 1) / 2].at) {
        due_place(rt, sh, i, sh->timers[(i - 1) / 2]);
        i = (i - 1) / 2;
    }
    for (int64_t c; (c = 2 * i + 1) < sh->ntimers; i = c) {
        if (c + 1 < sh->ntimers && sh->timers[c + 1].at < sh->timers[c].at) c++;
        if (d.at <= sh->timers[c].at) break;
        due_place(rt, sh, i, sh->timers[c]);
    }
    due_place(rt, sh, i, d);
}

static inline void due_first(WeirShard *sh) {
    __atomic_store_n(&sh->due_at, sh->ntimers ? sh->timers[0].at : 0, __ATOMIC_SEQ_CST);
}

// The shards that may have a timer in flight, for the many tables whose tasks have none, or few.
static inline WeirShard *timed_of(WeirSlotsRt *rt) {
    return __atomic_load_n(&rt->timed, __ATOMIC_SEQ_CST);
}

// Notes the deadline of timer `idx`, `ns` from now, before its op is submitted on this thread's
// worker. Only where another thread may look for it.
static void due_add(WeirSlotsRt *rt, int64_t idx, int64_t gen, int64_t ns) {
    if (!par_mode || serial_me) return;
    WeirShard *me = my_shard(rt);
    int64_t now = weir_dev_now(), at = ns <= 0 ? now : ns > INT64_MAX - DUE_NS - now ? INT64_MAX - DUE_NS : now + ns;
    pthread_mutex_lock(&me->lock);
    if (!me->timers) {
        me->next_timed = timed_of(rt);
        while (!__atomic_compare_exchange_n(&rt->timed, &me->next_timed, me, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {}
    }
    if (me->ntimers == me->timer_cap) {
        me->timer_cap = me->timer_cap ? me->timer_cap * 2 : 16;
        me->timers = (WeirDue *)raw_grow(me->timers, (size_t)me->timer_cap, sizeof(WeirDue));
    }
    due_sift(rt, me, me->ntimers++, (WeirDue){at, idx, gen});
    due_first(me);
    pthread_mutex_unlock(&me->lock);
}

// Under the shard's lock: takes the timer at place `i` off the heap.
static WeirDue due_remove(WeirSlotsRt *rt, WeirShard *sh, int64_t i) {
    WeirDue d = sh->timers[i], last = sh->timers[--sh->ntimers];
    if (i < sh->ntimers) due_sift(rt, sh, i, last);
    slot_at(rt, d.idx)->next_free = 0;
    due_first(sh);
    return d;
}

// The owner applied its timer `idx`, whose continuation is not readied yet: its deadline goes, unless
// another thread has taken it.
static void due_done(WeirSlotsRt *rt, int64_t idx) {
    WeirShard *me = my_shard(rt);
    pthread_mutex_lock(&me->lock);
    int64_t i = slot_at(rt, idx)->next_free;
    if (i) due_remove(rt, me, i - 1);
    pthread_mutex_unlock(&me->lock);
    me->due_seen = -1; // others may have gone by its end (`timers_kept`)
}

// When the first timer is overdue whose owner runs a task, which may compute past it, or (`all`) the
// first of any; 0: none.
static int64_t timers_overdue_at(WeirSlotsRt *rt, int all) {
    int64_t first = 0;
    for (WeirShard *s = timed_of(rt); s; s = s->next_timed) {
        int64_t at = __atomic_load_n(&s->due_at, __ATOMIC_SEQ_CST);
        if (!at || (first && first <= at + DUE_NS)) continue;
        if (all || !__atomic_load_n(&s->idle, __ATOMIC_SEQ_CST)) first = at + DUE_NS;
    }
    return first;
}

// Whether a sleeper looks by `at`: the one that said so, or one of the first few whose own timer ends
// by then. The latter says who is left as it goes on with a task (`timers_told`).
static int timers_kept(WeirSlotsRt *rt, int64_t at) {
    int64_t keep = __atomic_load_n(&rt->keep_at, __ATOMIC_SEQ_CST);
    if (keep > KEEP_TOLD && keep <= at) return 1;
    int most = 8;
    for (int w = 0; w < SHARD_WORDS; w++) {
        for (uint64_t bits = __atomic_load_n(&rt->napping[w], __ATOMIC_SEQ_CST); bits; bits &= bits - 1) {
            WeirShard *s = __atomic_load_n(&rt->by_idx[w * 64 + __builtin_ctzll(bits)], __ATOMIC_ACQUIRE);
            int64_t due = __atomic_load_n(&s->due_at, __ATOMIC_SEQ_CST);
            if (due && due <= at && __atomic_load_n(&s->idle, __ATOMIC_SEQ_CST)) return 1;
            if (!--most) return 0;
        }
    }
    return 0;
}

// Whether a timer whose owner runs a task has no sleeper that looks in time.
static int timers_unkept(WeirSlotsRt *rt) {
    int64_t at = timers_overdue_at(rt, 0);
    return at && !timers_kept(rt, at);
}

// Whether what `choice` was made for is queued yet, for others than an idle owner to take. For
// `CHOICE_ANY`, whether anything is, or a batch is on its way between two shards, or a timer has
// nobody that looks for it.
static int choice_waits(WeirSlotsRt *rt, uint64_t choice) {
    if (!(choice & CHOICE_SHARD)) {
        uint32_t on = __atomic_load_n(&rt->batches_on, __ATOMIC_SEQ_CST);
        for (WeirShard *s = shards_of(rt); s; s = shard_next(s)) {
            if (shard_stealable(s)) return 1;
        }
        return __atomic_load_n(&rt->batches_off, __ATOMIC_SEQ_CST) != on || timers_unkept(rt);
    }
    WeirShard *s = choice_shard(rt, choice);
    pthread_mutex_lock(&s->lock);
    int waits = s->q_len > __atomic_load_n(&s->idle, __ATOMIC_SEQ_CST);
    pthread_mutex_unlock(&s->lock);
    return waits;
}

// Ends what this thread owes, as it leaves with a continuation or for good. Of those that hold a
// choice for one shard the last to spend it passes it on, where something is queued there yet: it
// counts itself out before it looks, so it sees what each before it left. A choice is served as well
// where another watches (`next_until`). Every continuation taken goes through here (`taken_next`).
__attribute__((noinline)) static void duty_end(WeirSlotsRt *rt, WeirShard *me) {
    uint64_t duty = me->duty;
    me->duty = 0;
    if (choice_held(rt, duty, -1) > 0 || __atomic_load_n(&rt->watch, __ATOMIC_SEQ_CST)) return;
    // It may have been chosen to look for overdue timers: an owner tells again from here on, and what
    // one left to this thread before, `choice_waits` sees.
    int64_t told = KEEP_TOLD;
    if (!(duty & CHOICE_SHARD)) __atomic_compare_exchange_n(&rt->keep_at, &told, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    if (choice_waits(rt, duty)) next_notify(rt, me, NULL, duty);
}

// This thread takes up a choice made of it (0: none was).
static inline void duty_add(WeirShard *me, uint64_t choice) {
    if (choice == NAP_NONE || choice == NAP_OPEN || choice == CHOICE_QUIET) return;
    uint64_t had = me->duty;
    me->duty = choice_join(had, choice);
    choice_joined(me->rt, had, choice);
}

// Whether this thread, which looked and found nothing, spends its choice, so that it may sleep: not
// where what it was chosen for is queued yet and nobody watches.
static int duty_served(WeirSlotsRt *rt, WeirShard *me) {
    uint64_t duty = me->duty;
    if (!duty) return 1;
    choice_held(rt, duty, -1);
    if (!__atomic_load_n(&rt->watch, __ATOMIC_SEQ_CST) && choice_waits(rt, duty)) {
        choice_held(rt, duty, 1);
        return 0;
    }
    me->duty = 0;
    return 1;
}

// Whether a look that found nothing for a thread about to sleep has to be made again: a batch may
// have gone past it (`on` is `batches_on` before it), or the thread's choice is not served.
static int look_again(WeirSlotsRt *rt, WeirShard *me, uint32_t on) {
    return __atomic_load_n(&rt->batches_off, __ATOMIC_SEQ_CST) != on || !duty_served(rt, me);
}

// Whether the one continuation on this thread's shard `me`, pushed by the task the thread runs,
// needs no wake: the thread takes it once that task suspends, and where the task computes on
// instead, the watcher finds it (`next_until`). Woken for it, a sleeper would race the owner, and
// a message passed round a ring of tasks would cost a wake a hop. The fence orders the push before
// both loads: a watcher that stops watching does so before the look it makes next, so either
// `watch` reads 0 here or that look sees the push. A worker whose lone continuation a thief had to
// take tells of the next `LATE_PUSHES` at once.
__attribute__((noinline)) static int lone_watched(WeirSlotsRt *rt, WeirShard *me) {
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    if (__atomic_load_n(&rt->sleepers, __ATOMIC_SEQ_CST) == 0) return 1;
    int32_t late = __atomic_load_n(&me->late, __ATOMIC_RELAXED);
    if (late > 0) __atomic_store_n(&me->late, late - 1, __ATOMIC_RELAXED);
    return late <= 0 && __atomic_load_n(&rt->watch, __ATOMIC_SEQ_CST) &&
           __atomic_load_n(&me->running, __ATOMIC_SEQ_CST) > 0;
}

// After a push behind `was` others on this thread's shard: whether an idle owner takes it, a sleeper was
// chosen for it or watches.
static inline int ready_told(WeirSlotsRt *rt, WeirShard *me, int64_t was) {
    if (was == 0 && (__atomic_load_n(&me->idle, __ATOMIC_RELAXED))) return 1;
    if (was == 0 && lone_watched(rt, me)) return __atomic_load_n(&rt->sleepers, __ATOMIC_SEQ_CST) != 0;
    return next_sleepers(rt) && next_choose(rt, me, NULL, choice_of(me));
}

// Readies `k` on this thread's shard, its completion entry `slot` (index + 1; 0: none). A sleeper
// is woken unless an idle owner takes it next, or a busy one does under a watcher's eye.
static void ready_push(WeirSlotsRt *rt, WeirFrame *k, int32_t slot) {
    WeirShard *me = my_shard(rt);
    int64_t was = shard_push(me, k, slot);
    if (!ready_told(rt, me, was)) hire(rt, was + 1);
}

// This thread's own oldest ready continuation, counted running on it, or null.
static WeirFrame *shard_pop(WeirShard *me) {
    WeirFrame *k = NULL;
    pthread_mutex_lock(&me->lock);
    if (me->q_len > 0) {
        // Before the count: a look that sees one fewer finds the owner idle no more, so none left
        // here passes for the one an idle owner takes next.
        if (__atomic_load_n(&me->idle, __ATOMIC_RELAXED)) __atomic_store_n(&me->idle, 0, __ATOMIC_SEQ_CST);
        k = *ring_at(me, 0);
        me->ring_head++;
        __atomic_store_n(&me->q_len, me->q_len - 1, __ATOMIC_SEQ_CST);
        if (me->q_len == 0 && me->idx < SHARD_BITS) {
            __atomic_and_fetch(&me->rt->nonempty[me->idx / 64], ~((uint64_t)1 << (me->idx % 64)), __ATOMIC_SEQ_CST);
        }
        __atomic_add_fetch(&me->running, 1, __ATOMIC_SEQ_CST);
        shard_changed(me);
    }
    pthread_mutex_unlock(&me->lock);
    return k;
}

// A steal takes the victim's oldest continuation and moves up to `STEAL_MAX - 1` of the next ones
// (half of what is stealable past it) to the stealer's own queue, in order, so a queue many
// threads drain costs its lock once per batch rather than once per continuation (decision 1741:
// 262,144 tasks of 100 steps on four workers took 9.4× one worker's CPU on the victim's lock).
enum { STEAL_MAX = 64 };

// The oldest continuation of `from` past `keep` ones, counted running on `me`, or null, with a
// batch of the next ones, `most` in all, moved to `me`'s queue, ahead of anything queued on `me`
// since (older first, so `me` stays first-in first-out); the batch is covered by the running count
// of the one taken until it is queued, so no quiet check misses it in between. Invariant: no batch
// moves while another thread sleeps, so what a sleeper was chosen for is taken to run or keeps its
// place. One that falls asleep meanwhile reads the two counts of batches (`look_again`): it counts
// itself in `sleepers` before it looks, and `batches_off` is raised before `sleepers` is read.
static WeirFrame *shard_steal(WeirShard *from, WeirShard *me, int64_t most) {
    WeirFrame *k = NULL, *batch[STEAL_MAX - 1];
    int64_t moved = 0;
    // Counted before it leaves `from`, so a quiet check never misses it in between.
    pthread_mutex_lock(&me->lock);
    __atomic_add_fetch(&me->running, 1, __ATOMIC_SEQ_CST);
    shard_changed(me);
    pthread_mutex_unlock(&me->lock);
    pthread_mutex_lock(&from->lock);
    // An idle owner's next is its own. Read under the lock its pop lowers it under: read before, it
    // would keep for the owner what that left behind.
    int64_t keep = __atomic_load_n(&from->idle, __ATOMIC_SEQ_CST);
    if (from->q_len > keep) {
        k = *ring_at(from, 0);
        if (from->q_len == 1) __atomic_store_n(&from->late, LATE_PUSHES, __ATOMIC_RELAXED);
        int64_t left = from->q_len - 1;
        int64_t extra = (left - keep) / 2;
        if (extra > most - 1) extra = most - 1;
        int64_t self = __atomic_load_n(&me->idle, __ATOMIC_RELAXED);
        if (extra > 0 && __atomic_load_n(&me->rt->sleepers, __ATOMIC_RELAXED) <= self) {
            __atomic_add_fetch(&me->rt->batches_off, 1, __ATOMIC_SEQ_CST);
            if (__atomic_load_n(&me->rt->sleepers, __ATOMIC_SEQ_CST) <= self) moved = extra;
            else __atomic_add_fetch(&me->rt->batches_on, 1, __ATOMIC_SEQ_CST);
        }
        for (int64_t j = 0; j < moved; j++) batch[j] = *ring_at(from, 1 + j);
        left -= moved;
        from->ring_head += 1 + (uint64_t)moved;
        __atomic_store_n(&from->q_len, left, __ATOMIC_SEQ_CST);
        shard_changed(from);
        if (left == 0 && from->idx < SHARD_BITS) {
            __atomic_and_fetch(&from->rt->nonempty[from->idx / 64], ~((uint64_t)1 << (from->idx % 64)),
                               __ATOMIC_SEQ_CST);
        }
    }
    pthread_mutex_unlock(&from->lock);
    if (k && __atomic_load_n(&me->idle, __ATOMIC_RELAXED)) __atomic_store_n(&me->idle, 0, __ATOMIC_SEQ_CST);
    if (moved) {
        pthread_mutex_lock(&me->lock);
        int64_t was = me->q_len;
        ring_reserve(me, moved);
        me->ring_head -= (uint64_t)moved;
        for (int64_t j = 0; j < moved; j++) *ring_at(me, j) = batch[j];
        __atomic_store_n(&me->q_len, was + moved, __ATOMIC_SEQ_CST);
        shard_changed(me);
        if (was == 0 && me->idx < SHARD_BITS) {
            __atomic_or_fetch(&me->rt->nonempty[me->idx / 64], (uint64_t)1 << (me->idx % 64), __ATOMIC_SEQ_CST);
        }
        pthread_mutex_unlock(&me->lock);
        progress_bump();
        __atomic_add_fetch(&me->rt->batches_on, 1, __ATOMIC_SEQ_CST);
    }
    if (!k && __atomic_sub_fetch(&me->running, 1, __ATOMIC_SEQ_CST) <= 0) quiet_notify(me->rt, me);
    return k;
}

// This thread's own oldest ready continuation, else one stolen from another shard.
static WeirFrame *next_take(WeirShard *me) {
    WeirFrame *k = shard_len(me) > 0 ? shard_pop(me) : NULL;
    WeirSlotsRt *rt = me->rt;
    for (WeirShard *s = shards_of(rt); !k && s && s->idx >= SHARD_BITS; s = shard_next(s)) {
        if (s != me && shard_stealable(s)) {
            k = shard_steal(s, me, STEAL_MAX);
        }
    }
    for (int w = 0; !k && w < SHARD_WORDS; w++) {
        uint64_t bits = __atomic_load_n(&rt->nonempty[w], __ATOMIC_SEQ_CST);
        while (!k && bits) {
            WeirShard *s = __atomic_load_n(&rt->by_idx[w * 64 + __builtin_ctzll(bits)], __ATOMIC_ACQUIRE);
            bits &= bits - 1;
            if (s && s != me && shard_stealable(s)) {
                k = shard_steal(s, me, STEAL_MAX);
            }
        }
    }
    return k;
}

// Whether `s` holds a continuation, and in `at` the place of the oldest in its ring, which may be any
// number (`shard_steal`).
static int shard_oldest(WeirShard *s, uint64_t *at) {
    if (shard_len(s) <= 0) return 0;
    pthread_mutex_lock(&s->lock);
    int one = s->q_len > 0;
    *at = s->ring_head;
    pthread_mutex_unlock(&s->lock);
    return one;
}

// At a device turn: a continuation queued behind one that holds its thread, in a blocking call or
// a computation, or null. A thread steals only when its own queue is empty, which it never is
// while its tasks yield in a loop, so it looks at each other shard in turn, from one turn to the
// next: one whose oldest is the one it was has an owner that took nothing, whatever that owner
// queued since, and it takes that oldest, alone, since a batch goes ahead of its own queue.
static WeirFrame *take_held(WeirShard *me) {
    WeirShard *s = me->watched;
    WeirFrame *k = NULL;
    uint64_t at;
    if (s && me->seen_one && shard_oldest(s, &at) && at == me->seen && shard_stealable(s)) {
        k = shard_steal(s, me, 1);
    }
    s = s ? shard_next(s) : NULL;
    if (!s) s = shards_of(me->rt);
    if (s == me) s = shard_next(s);
    me->watched = s;
    if (s) me->seen_one = shard_oldest(s, &me->seen);
    return k;
}

// A shard keeps at most `SHARD_FREE_MAX` free slots and hands half to the table past that: the
// thread that frees a slot (its taker) need not be the one that allocates the next.
enum { SHARD_FREE_MAX = 64 };

static void slot_free(WeirSlotsRt *rt, WeirShard *me, int64_t i) {
    WeirSlot *s = slot_at(rt, i);
    s->cont = NULL;
    slot_set(s, 0, SLOT_FREE);
    s->next_free = me->free_head;
    me->free_head = i + 1;
    if (++me->free_len <= SHARD_FREE_MAX) return;
    rt_enter();
    for (; me->free_len > SHARD_FREE_MAX / 2; me->free_len--) {
        int64_t j = me->free_head - 1;
        me->free_head = slot_at(rt, j)->next_free;
        slot_at(rt, j)->next_free = rt->free_head;
        rt->free_head = j + 1;
    }
    rt_leave();
}

// The slot `w` names in `rt`, or -1 when the key is another table's or stale.
static int64_t slot_key(WeirSlotsRt *rt, const WeirWaker *w) {
    if (w->gen == 0 || w->slot < 0 || w->slot >= __atomic_load_n(&rt->len, __ATOMIC_ACQUIRE)) return -1;
    int64_t tag = slot_tag(slot_at(rt, w->slot));
    return tag_state(tag) != SLOT_FREE && tag_gen(tag) == w->gen ? w->slot : -1;
}

// The real I/O backend (decision 390, `rt_dev.h`), unless `WEIR_DEVICE=sim`. A thread takes a
// worker when it first submits an op or runs `sys_run`, and keeps it until its branch ends. A key
// indexes its owner's registry: a slot entry, or a `sys_run` caller's result. Only the owner
// submits to and reaps from its worker. Other threads queue cancels and wake it.
//
// A worker's `lock` (decision 1240) orders its owner's completions against other threads'
// cancels, with no runtime lock: the owner takes a slot out of INFLIGHT and frees its key under
// it, a canceller re-reads the slot's state under it before it names the key, so a cancel never
// reaches a key since reused. The key array grows and the cancel list changes under it too. It
// nests inside the runtime lock, and nothing is taken while it is held.
RT_SHARED int dev_real = 0;
// Whether the simulated world ever started a program: until then no wait is for one.
RT_SHARED int sim_children = 0;
// Keys in flight on every worker (atomic): while any is live, a stalled round waits for a completion.
static int64_t dev_live_total = 0;

// A `sys_run` op's result, on its caller's stack until `done` is set.
typedef struct WeirSysRes {
    int64_t tag, val;
    int done;
} WeirSysRes;

// A `sys_run_in` call's wait on this thread's worker (R-Sys clause 7): its result, and the table
// whose cancel request ends the wait.
typedef struct WeirRunIn {
    WeirSysRes *res;
    WeirSlotsRt *rt;
} WeirRunIn;

// The wait of an op run on the calling thread on the simulator (`sim_wait`): the op it waits to be
// enabled, null for a sleep, which only its deadline ends; that deadline on the device clock,
// INT64_MAX with an op that has none; the table whose cancel request ends it (`sys_run_in`) or null;
// and whether its deadline fell due.
typedef struct WeirSleep {
    const WeirPending *p;
    int64_t until;
    WeirSlotsRt *rt;
    int due;
} WeirSleep;

// A submitted op: a slot entry (`rt`, `idx`), or a `sys_run` result (`sys`). Free keys link
// through `next_free` (index + 1; 0: none).
typedef struct DevKey {
    WeirSlotsRt *rt;
    int64_t idx;
    WeirSysRes *sys;
    int queued, issued;
    int64_t next_free;
} DevKey;

typedef struct DevWorker {
    pthread_mutex_t lock;
    int taken;
    DevKey *keys;
    int64_t cap, nlive;
    int64_t free_key; // index + 1 of the first free key; 0: none
    int64_t *cancels; // keys whose cancel another thread queued for the owner, under `lock`
    int64_t ncancel, cap_cancel; // `ncancel` atomic, written under `lock`
    // atomic, the owner's: odd while it applies completions, one more at each start and end
    // (`dev_apply_batch`), which `slot_drop` waits out (`dev_batches_end`)
    uint32_t applying;
    int32_t pumps; // atomic: 1 while the owner waits in the kernel for its completions (`dev_pump`)
} DevWorker;

// Each lock statically initialised, so starting touches none of the table's pages: an entry is
// first written when a thread claims it (`dev_me`).
static DevWorker dev_workers[WEIR_DEV_MAX_WORKERS] = {
    [0 ... WEIR_DEV_MAX_WORKERS - 1] = {.lock = PTHREAD_MUTEX_INITIALIZER},
};

// atomic: how many of them a thread ever claimed, the first ones
static int dev_workers_used = 0;

#endif

// Grows harness state (device registries, simulator descriptors, backlogs, inboxes) with plain
// `realloc`, not the program's heap: the real backend keeps that state in the kernel, so the
// program's allocation counts match the simulator's.
static void *raw_grow(void *p, size_t n, size_t size) {
    size_t bytes;
    void *q = __builtin_mul_overflow(n, size, &bytes) || bytes > PTRDIFF_MAX ? NULL : realloc(p, bytes);
    if (!q) rt_halt("out of memory");
    return q;
}

#if !defined(WEIR_RT_SCHED)

// Under the lock: attaches this thread to a free worker, once. Its first submit or `sys_run` does
// so. 0, or the errno of an attach that failed for exhaustion (`weir_dev_exhausted`): the thread
// stays without a worker and tries again at its next device use (decision 576). A full pool, a
// limit of the runtime rather than of the process, and any other attach error halt.
static int dev_me(void) {
    if (dev_w >= 0) return 0;
    int w = 0;
    while (w < WEIR_DEV_MAX_WORKERS && dev_workers[w].taken) w++;
    if (w == WEIR_DEV_MAX_WORKERS) rt_halt("too many threads use the device");
    int r = weir_dev_attach(w);
    if (r < 0) {
        if (weir_dev_exhausted(-r)) return -r;
        rt_halt("a device worker could not be attached");
    }
    dev_workers[w].taken = 1;
    if (w >= dev_workers_used) __atomic_store_n(&dev_workers_used, w + 1, __ATOMIC_RELEASE);
    dev_w = w;
    return 0;
}

// Under the lock: releases this thread's worker. Its keys must all have been reaped.
static void dev_release_me(void) {
    weir_dev_detach(dev_w);
    dev_workers[dev_w].taken = 0;
    dev_w = -1;
}

// A free key on this thread's worker, for a slot entry (`rt`, `idx`) or a `sys_run` result
// (`sys`). Only the owner touches its keys without the worker's lock; cancellers read them under
// it, so the array is replaced under it, allocated before so that a halt holds no lock.
static int64_t dev_key_new(WeirSlotsRt *rt, int64_t idx, WeirSysRes *sys) {
    DevWorker *dw = &dev_workers[dev_w];
    if (!dw->free_key) {
        int64_t ncap = dw->cap ? dw->cap * 2 : 16;
        DevKey *keys = (DevKey *)raw_grow(NULL, (size_t)ncap, sizeof(DevKey));
        for (int64_t j = dw->cap; j < ncap; j++) {
            keys[j] = (DevKey){.next_free = j + 2 <= ncap ? j + 2 : 0};
        }
        // Copied under the lock: another thread queues a cancel there, or takes a timer over.
        pthread_mutex_lock(&dw->lock);
        DevKey *old = dw->keys;
        if (dw->cap) memcpy(keys, old, (size_t)dw->cap * sizeof(DevKey));
        dw->keys = keys;
        pthread_mutex_unlock(&dw->lock);
        free(old);
        dw->free_key = dw->cap + 1;
        dw->cap = ncap;
    }
    int64_t k = dw->free_key - 1;
    DevKey *e = &dw->keys[k];
    dw->free_key = e->next_free;
    e->rt = rt;
    e->idx = idx;
    e->sys = sys;
    e->queued = 0;
    e->issued = 0;
    dw->nlive++;
    __atomic_add_fetch(&dev_live_total, 1, __ATOMIC_RELAXED);
    return k;
}

// Under the worker's lock (`dev_apply_batch`): a cancel queued for the key's op dies with it,
// its entry on `cancels` skipped by the drain (`dev_drain_cancels`).
static void dev_key_free(DevWorker *dw, int64_t k) {
    DevKey *e = &dw->keys[k];
    e->rt = NULL;
    e->sys = NULL;
    e->queued = 0;
    e->next_free = dw->free_key;
    dw->free_key = k + 1;
    dw->nlive--;
    __atomic_sub_fetch(&dev_live_total, 1, __ATOMIC_RELAXED);
}

// Requests the kernel cancel of key `k` on worker `w`, once. Only `w`'s owner calls this, under its
// lock: its ring is single-issuer.
static void dev_issue_cancel(int w, int64_t k) {
    DevKey *e = &dev_workers[w].keys[k];
    e->queued = 0;
    if (!e->issued) {
        e->issued = 1;
        weir_dev_cancel(w, (uint64_t)k);
    }
}

// The owner issues the cancels other threads queued (`dev_cancel_slot`, `park_wake`) before it
// applies any completion. A cancel queued between this drain and the apply that completes its op
// stays listed after its key is freed and handed to the owner's next op (decision 11700: that op
// answered `Err(ECANCELED)`), so only a key still queued is issued; a key queued again for its
// new op is listed twice and issued once.
static void dev_drain_cancels(void) {
    DevWorker *dw = &dev_workers[dev_w];
    if (!__atomic_load_n(&dw->ncancel, __ATOMIC_SEQ_CST)) return;
    pthread_mutex_lock(&dw->lock);
    for (int64_t j = 0; j < dw->ncancel; j++) {
        // Invariant: a listed cancel is issued only for the op that queued it, whose key is still queued.
        if (dw->keys[dw->cancels[j]].queued) dev_issue_cancel(dev_w, dw->cancels[j]);
    }
    __atomic_store_n(&dw->ncancel, 0, __ATOMIC_RELAXED);
    pthread_mutex_unlock(&dw->lock);
}

// Under worker `w`'s lock, its key `key` in flight: its owner issues the kernel cancel, now if
// that is this thread, else at its next pump, queued once; whether the owner must be woken (after
// the lock is left).
static int dev_queue_cancel(DevWorker *dw, int w, int64_t key) {
    if (w == dev_w) {
        dev_issue_cancel(w, key);
        return 0;
    }
    DevKey *e = &dw->keys[key];
    if (e->queued || e->issued) return 0;
    e->queued = 1;
    if (dw->ncancel == dw->cap_cancel) {
        int64_t ncap = dw->cap_cancel ? dw->cap_cancel * 2 : 16;
        dw->cancels = (int64_t *)raw_grow(dw->cancels, (size_t)ncap, sizeof(int64_t));
        dw->cap_cancel = ncap;
    }
    dw->cancels[dw->ncancel] = key;
    __atomic_store_n(&dw->ncancel, dw->ncancel + 1, __ATOMIC_SEQ_CST);
    return 1;
}

// Sleeps and timed parks in flight that reached no worker (`dev_submit_unattached`), changed under
// the runtime lock, read atomically by a nap: while any is, every thread applies those that
// complete (`unattached_apply`) before it waits and bounds its wait by the earliest deadline
// (`park_due`), kernel waits included (`dev_pump`, `dev_pump_idle`). No reaper need be waiting:
// an executor's threads may all be in `slot_next` while tasks block theirs (decision 16224).
static int64_t unattached_timers = 0;

static int unattached_apply(void);
static void sim_turn(void);

// Under the runtime lock: a `once` op's cancel (decision 390), for slot `s` seen in flight at
// generation `gen`. Its owner issues the kernel cancel (`dev_queue_cancel`). The owner completes
// without the runtime lock, so the state is read again under its worker's lock, where the key
// stays live while the slot is in flight.
static void dev_cancel_slot(WeirSlot *s, int64_t gen) {
    // Stored (release) before the slot was published; a later submit may store it again, and then
    // the state read after it (acquire) is that submit's or later, which the checks below reject.
    int w = __atomic_load_n(&s->dev_worker, __ATOMIC_ACQUIRE);
    if (w < 0) {
        // A timer that reached no worker (`dev_submit_unattached`): the cancel completes it now,
        // under the runtime lock, held here.
        if (slot_tag(s) == tag_of(gen, SLOT_INFLIGHT)) {
            if (s->once) __atomic_store_n(&s->cancel, 1, __ATOMIC_RELAXED);
            if (unattached_apply()) rt_wake();
        }
        return;
    }
    DevWorker *dw = &dev_workers[w];
    int wake = 0;
    pthread_mutex_lock(&dw->lock);
    if (slot_tag(s) == tag_of(gen, SLOT_INFLIGHT) && s->once && !s->cancel) {
        __atomic_store_n(&s->cancel, 1, __ATOMIC_RELAXED);
        wake = dev_queue_cancel(dw, w, s->dev_key);
    }
    pthread_mutex_unlock(&dw->lock);
    if (wake) weir_dev_wake(w);
}

// `slot_wake` of slot `s`, seen in flight at generation `gen` (R-Device clause 6, systems.md
// §27.6): a timed park not yet woken is marked woken, so it completes `true` whatever its timer
// or a cancel answers (a wake that answered `true` is never undone), and on a worker its timer's
// removal is requested as a cancel is; 1 then. Any other op in flight takes no wake: 0. Checked
// under the lock its completion is applied under, so of a wake and a completion the first wins.
static uint8_t park_wake(WeirSlot *s, int64_t gen) {
    int w = __atomic_load_n(&s->dev_worker, __ATOMIC_ACQUIRE);
    int woke = 0, wake = 0;
    if (w < 0) {
        rt_enter();
        if (slot_tag(s) == tag_of(gen, SLOT_INFLIGHT) && s->pend.op == WEIR_DEV_PARK_TIMEOUT &&
            !s->woken) {
            s->woken = woke = 1;
            if (unattached_apply()) rt_wake(); // one that reached no worker completes now
        }
        rt_leave();
        return (uint8_t)woke;
    }
    DevWorker *dw = &dev_workers[w];
    pthread_mutex_lock(&dw->lock);
    if (slot_tag(s) == tag_of(gen, SLOT_INFLIGHT) && s->pend.op == WEIR_DEV_PARK_TIMEOUT &&
        !s->woken) {
        s->woken = woke = 1;
        wake = dev_queue_cancel(dw, w, s->dev_key);
    }
    pthread_mutex_unlock(&dw->lock);
    if (wake) weir_dev_wake(w);
    return (uint8_t)woke;
}

// Takes in-flight entry `i` of `rt` out of INFLIGHT with a device result (`ok`, `val`), as
// `device_complete` would give it; its continuation, which `slot_ready` readies. Under the runtime
// lock (an entry that reached no worker) or under its worker's lock. A timed park answers `true`
// when woken, else its cancel or its timer's `false` (the timer's ETIME or a removal's ECANCELED).
static WeirFrame *slot_finish(WeirSlotsRt *rt, int64_t i, int64_t ok, int64_t val) {
    WeirSlot *s = slot_at(rt, i);
    fd_sync_done(&s->pend, ok, val);
    int cancelled = !ok && val == ECANCELED && s->cancel;
    WeirCompletion r;
    if (s->pend.op == WEIR_DEV_PARK_TIMEOUT) r = (WeirCompletion){0, s->woken, !s->woken && cancelled};
    else if (ok) r = (WeirCompletion){0, val, 0};
    else if (cancelled) r = (WeirCompletion){0, 0, 1};
    else r = (WeirCompletion){1, weir_errno(val), 0};
    s->done = r;
    s->dev_key = -1;
    slot_set(s, tag_gen(slot_tag(s)), SLOT_DONE);
    return s->cont;
}

// Test-only (`WEIR_RT=--stress-drain-us <n>`): the microseconds a pump pauses between issuing the
// queued cancels and applying the batch it reaped, so that another thread's cancel or wake lands in
// between (decision 11700's regression test), and a completion between counting the table's last op
// out of flight and looking at the table, so that another thread drops it there (decision 16750's);
// 0 without the flag.
RT_SHARED int64_t stress_drain_us = 0;

// Readies a finished entry's continuation `k` (entry `i` of `rt`), then counts the entry out of
// flight: until it is queued, the table is not quiet and `slot_inflight` still counts it, so no
// thread ends its scheduler loop past it. A reaper waits on `reaped`.
static void slot_ready(WeirSlotsRt *rt, int64_t i, WeirFrame *k) {
    ready_push(rt, k, (int32_t)(i + 1));
    int64_t left = __atomic_sub_fetch(&rt->inflight, 1, __ATOMIC_SEQ_CST);
    __atomic_add_fetch(&rt->reaped, 1, __ATOMIC_SEQ_CST);
    // Invariant: of the last finisher and the last completion, the later one wakes the sleepers of
    // the table gone idle. Another thread may take `k` and finish it before the count above falls:
    // its `quiet_notify` still saw this entry in flight and woke no one.
    if (left == 0) {
        if (stress_drain_us > 0) usleep((useconds_t)stress_drain_us);
        quiet_notify(rt, my_shard(rt));
    }
}

static int dev_timer(int64_t op);

// Applies `n` (at most 64) completions from this thread's worker: `sys_run` results and slot
// entries. Under the worker's lock, each entry leaves INFLIGHT and its key is freed (a cancel
// re-reads the state under it); its continuation is readied after, without it. `locked`: the
// caller holds the runtime lock, and wakes the registry after any completion, as before; without
// it, the registry is woken only when a reaper, a `par_sequential` round or this thread's own
// `sys_run` may wait on the batch (decision 1240).
//
// Invariant: a table outlives every batch that completes an op of it. `slot_ready` touches the table
// after it counted the op out of flight, when an executor may leave its loop and drop the table on
// another thread: one inside a task that another thread went on with, its op on the first one's
// ring. The drop comes after that count, so it reads `applying` odd, or the batch over, and waits.
static void dev_apply_batch(const WeirDevCqe *cq, int n, int locked) {
    DevWorker *dw = &dev_workers[dev_w];
    __atomic_store_n(&dw->applying, dw->applying + 1, __ATOMIC_RELAXED);
    WeirSlotsRt *rts[64];
    int64_t idxs[64];
    WeirFrame *ks[64];
    int m = 0, sys = 0;
    pthread_mutex_lock(&dw->lock);
    for (int j = 0; j < n; j++) {
        int64_t k = (int64_t)cq[j].key;
        DevKey *e = &dw->keys[k];
        if (e->sys) {
            e->sys->tag = cq[j].ok ? 0 : 1;
            e->sys->val = cq[j].val;
            e->sys->done = 1;
            sys = 1;
        } else if (e->rt) { // else a timer that another thread completed (`timers_take`)
            rts[m] = e->rt;
            idxs[m] = e->idx;
            ks[m] = slot_finish(e->rt, e->idx, cq[j].ok, cq[j].val);
            m++;
        }
        dev_key_free(dw, k);
    }
    pthread_mutex_unlock(&dw->lock);
    for (int j = 0; j < m; j++) {
        if (dev_timer(slot_at(rts[j], idxs[j])->pend.op)) due_done(rts[j], idxs[j]);
        slot_ready(rts[j], idxs[j], ks[j]);
    }
    __atomic_store_n(&dw->applying, dw->applying + 1, __ATOMIC_RELEASE);
    int wake = locked ? n > 0
                      : sys || __atomic_load_n(&reap_waiters, __ATOMIC_SEQ_CST) > 0 ||
                            __atomic_load_n(&seq_waiting, __ATOMIC_SEQ_CST) > 0;
    if (wake) {
        rt_enter();
        rt_wake();
        rt_leave();
    }
}

// Waits until each batch of completions begun is applied. No lock is held: a batch takes shards'
// locks and may take the runtime's.
static void dev_batches_end(void) {
    for (int w = 0, n = __atomic_load_n(&dev_workers_used, __ATOMIC_ACQUIRE); w < n; w++) {
        const uint32_t *at = &dev_workers[w].applying;
        uint32_t was = __atomic_load_n(at, __ATOMIC_ACQUIRE);
        while ((was & 1) && __atomic_load_n(at, __ATOMIC_ACQUIRE) == was) sched_yield();
    }
}

// Issues the queued cancels, then applies the `n` completions `cq` reaped: a key freed by the
// batch takes its queued cancel with it (`dev_key_free`).
static void dev_drain_apply(const WeirDevCqe *cq, int n, int locked) {
    dev_drain_cancels();
    if (stress_drain_us > 0 && n > 0) usleep((useconds_t)stress_drain_us);
    dev_apply_batch(cq, n, locked);
}

// Under the runtime lock: blocks until this thread's worker has completions, then applies them,
// then wakes the waiters the batch lets go on (a reaper waits on `reaped`). The lock is released
// during the kernel wait. Cancels queued meanwhile are issued before any completion is applied.
// Forward, under the runtime lock: the earliest deadline ahead of a timed park that reached no
// worker, INT64_MAX when none waits.
static int64_t park_due(void);

// After a kernel wait bounded by deadline `due`, under the runtime lock: once it has passed, a
// timer fell due, and whoever waits for what it readies goes on.
static void park_due_wake(int64_t due) {
    if (due != INT64_MAX && unattached_apply()) rt_wake();
}

static void dev_pump(int64_t until) {
    WeirDevCqe cq[64];
    // Cancels queued by other threads are issued before the wait: a wake is skipped unless the
    // owner sleeps, so none would arrive for them while it does.
    dev_drain_cancels();
    out_flush_locked();
    // Invariant: a thread's kernel wait ends by the earliest deadline of a timer that reached no
    // worker, which nothing else completes (decision 11706).
    if (unattached_apply()) {
        rt_wake();
        return;
    }
    int64_t due = park_due();
    weir_dev_sleep(dev_w, 1);
    __atomic_store_n(&dev_workers[dev_w].pumps, 1, __ATOMIC_RELAXED);
    pthread_mutex_unlock(&rt_lock);
    int n = weir_dev_reap_until(dev_w, cq, 64, due < until ? due : until);
    pthread_mutex_lock(&rt_lock);
    weir_dev_sleep(dev_w, 0);
    dev_drain_apply(cq, n, 1);
    __atomic_store_n(&dev_workers[dev_w].pumps, 0, __ATOMIC_RELAXED);
    park_due_wake(due);
}

// What ends a nap before its kernel wait: a notification, a continuation on its shard, a cancel
// queued on its worker.
static inline int nap_woken(const WeirShard *me) {
    return __atomic_load_n(&me->choice, __ATOMIC_SEQ_CST) != NAP_OPEN || shard_len(me) > 0 ||
           __atomic_load_n(&dev_workers[dev_w].ncancel, __ATOMIC_SEQ_CST);
}

// `dev_pump` for a thread napping in `slot_next` (`next_nap`) or `slot_reap` (`reap_nap`), with no
// runtime lock. Its wakers (`next_notify`, a queued cancel) hold no lock this thread holds, so
// what they publish is read after `sleeping` is set: a waker that found it unset wrote no wake,
// and is seen here instead. A spin before the wait was tried and rejected (decision 1740): with
// `DEFER_TASKRUN` a poll of the ring is an `io_uring_enter`, and polling every 5 µs for 50 µs
// cost the evented HTTP server 1.7–2.3× the instructions per connection it saved in wake-ups.
static void dev_pump_idle(const WeirShard *me, int64_t until) {
    WeirDevCqe cq[64];
    dev_drain_cancels();
    out_flush();
    int64_t due = INT64_MAX;
    if (__atomic_load_n(&unattached_timers, __ATOMIC_SEQ_CST)) {
        rt_enter();
        int applied = unattached_apply();
        if (applied) rt_wake();
        due = park_due(); // bounds the wait as `dev_pump`'s is bounded
        rt_leave();
        if (applied) return;
    }
    weir_dev_sleep(dev_w, 1);
    int n = weir_dev_reap_until(dev_w, cq, 64, nap_woken(me) ? 0 : due < until ? due : until);
    weir_dev_sleep(dev_w, 0);
    dev_drain_apply(cq, n, 0);
    if (due != INT64_MAX) {
        rt_enter();
        park_due_wake(due);
        rt_leave();
    }
}

// Submits what this thread's worker holds and applies what completed, waiting for nothing
// (`device_turn`). A thread with nothing in flight makes no system call. No lock is held.
static void dev_poll(void) {
    if (__atomic_load_n(&unattached_timers, __ATOMIC_SEQ_CST)) {
        rt_enter();
        if (unattached_apply()) rt_wake();
        rt_leave();
    }
    if (dev_w < 0 || dev_workers[dev_w].nlive == 0) return;
    WeirDevCqe cq[64];
    dev_drain_cancels();
    dev_drain_apply(cq, weir_dev_reap_until(dev_w, cq, 64, 0), 0);
}

// Forward: the device and the in-flight table answer the readiness of `WAIT_SIM`/`WAIT_REAP`.
uint8_t weir_rt_sim_enabled(const WeirPending *p);
int64_t weir_rt_sim_comes(const WeirPending *p);
static int listed_ready(WeirSlotsRt *rt);
RT_SHARED int sim_children;

// `weir_rt_sim_comes`, which every look at a wait asks: nothing is asked where there is no child.
static inline int64_t sim_comes(const WeirPending *p) {
    return sim_children ? weir_rt_sim_comes(p) : INT64_MAX;
}

static int listed_timer(WeirSlotsRt *rt);

// Whether waiter `w` can go on whatever the others do.
static int waiter_ready_now(const WeirWaiter *w) {
    switch (w->kind) {
    case WAIT_NEXT: {
        // Of serialised threads, on their one shard, as the interpreter's `runnable` has it: with
        // none ready one goes on once none runs, and a notice of a continuation another has taken
        // since lets none go first. On the simulated device any goes on that has an entry to
        // complete (`next_land`).
        const WeirShard *s = (const WeirShard *)w->p;
        return shard_len(s) > 0 || (serial_head ? !__atomic_load_n(&s->running, __ATOMIC_SEQ_CST)
                                                : __atomic_load_n(&w->choice, __ATOMIC_SEQ_CST) != 0) ||
               (!dev_real && listed_lands(s->rt));
    }
    case WAIT_LOCK: {
        // Free, or taken since without the parked bit: the waiter takes it or sets the bit again.
        int64_t word = __atomic_load_n((const int64_t *)w->p, __ATOMIC_RELAXED);
        return word == 0 || !(word & LOCK_PARKED);
    }
    case WAIT_REAP: {
        WeirSlotsRt *rt = (WeirSlotsRt *)w->p;
        // A completion was applied to the table on any thread (real backend), or nothing is left
        // in flight (simulated: a sibling completed the last entry, decision 3792), or a listed
        // entry completes now: one that reached no worker, or a simulated one that is enabled; or
        // (a real backend's sleeper, `reap_sleeps`) it was chosen to look for work.
        int moved = dev_real ? __atomic_load_n(&rt->reaped, __ATOMIC_SEQ_CST) != w->need
                             : !__atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST);
        return moved || listed_ready(rt) || __atomic_load_n(&w->choice, __ATOMIC_SEQ_CST);
    }
    case WAIT_RUN_IN: {
        const WeirRunIn *in = (const WeirRunIn *)w->p;
        return in->res->done || __atomic_load_n(&in->rt->cancel_all, __ATOMIC_SEQ_CST);
    }
    case WAIT_JOIN:
        return *(const int64_t *)w->p >= w->need;
    case WAIT_SIM: {
        const WeirSleep *z = (const WeirSleep *)w->p;
        return z->due || (z->rt && __atomic_load_n(&z->rt->cancel_all, __ATOMIC_SEQ_CST)) ||
               (z->p && weir_rt_sim_enabled(z->p));
    }
    }
    __builtin_unreachable(); // every `WeirWait` returns above
}

// Under the runtime lock, on the simulated device: whether a thread but the one of waiter `w`, or the
// caller's where that is null, can go on without time passing. Threads at once.
static int others_go_on(const WeirWaiter *w) {
    int64_t n = w ? 0 : 1;
    for (const WeirWaiter *o = waiters; o; o = o->next, n++) {
        if (o != w && waiter_ready_now(o)) return 1;
    }
    return n < live_threads;
}

// Whether `w` can go on. On the simulated device of threads at once a reaper completes a timer of a
// table that is not quiet only where no other thread can: two that find none ready both go to reap, and
// the second would move the clock over the task that the first readied. Threads in turn reap as the
// interpreter's do, whose other orders `weir explore` reaches (decision 17893).
static int waiter_ready(const WeirWaiter *w) {
    if (waiter_ready_now(w)) return 1;
    return !dev_real && w->kind == WAIT_REAP && listed_timer((WeirSlotsRt *)w->p) && !others_go_on(w);
}

// When time ends the wait `z`, INT64_MAX for never: at its deadline, or as the simulated child it
// waits for does something before, which may change while it waits.
static int64_t sleep_ends(const WeirSleep *z) {
    int64_t comes = z->p ? sim_comes(z->p) : INT64_MAX;
    return comes < z->until ? comes : z->until;
}

// The deadline waiter `w` still waits out on the device clock, or -1: it has none, or its wait is
// over.
static int64_t sleep_of(const WeirWaiter *w) {
    if (w->kind != WAIT_SIM || waiter_ready(w)) return -1;
    const WeirSleep *z = (const WeirSleep *)w->p;
    int64_t until = sleep_ends(z);
    return z->p && until == INT64_MAX ? -1 : until;
}

// Whether waiter `w` is a sleep still waiting whose turn comes before `pick`'s: an earlier
// deadline, or the same one, so the last of a tie in the order scanned wins, as `serial_pass`
// picks. The caller's own comes before its equals, since a sleep due when it is called completes
// at once, but after them where it waited for a timer first (`late`), as the interpreter's does.
static int sleep_before(const WeirWaiter *w, const WeirWaiter *pick, int late) {
    int64_t a = w ? sleep_of(w) : -1;
    if (a < 0 || !pick) return a >= 0;
    int64_t b = sleep_ends((const WeirSleep *)pick->p);
    return a < b || (a == b && (late ? w : pick) != my_waiter);
}

// The earliest deadline of a simulated sleep still waiting (the interpreter's `next_wake`), -1 when
// none waits. Under the runtime lock.
static int64_t sleep_next(void) {
    int64_t at = -1;
    if (!par_mode) return at;
    for (WeirWaiter *w = waiters; w; w = w->next) {
        int64_t u = sleep_of(w);
        if (u >= 0 && (at < 0 || u < at)) at = u;
    }
    return at;
}

// Under the runtime lock, on the simulator, when no thread can run: the sleep with the earliest
// deadline falls due (the interpreter's `due`), and its thread moves the clock to it
// (`sim_wait`), so time passes only when nothing else can happen. Serialised threads are
// scanned in creation order. Its waiter, or null when no thread sleeps.
static WeirWaiter *sleep_fire(int late) {
    WeirWaiter *pick = NULL;
    if (serial_head) {
        for (WeirSerial *s = serial_head; s; s = s->next) {
            if (sleep_before(s->w, pick, late)) pick = s->w;
        }
    } else {
        for (WeirWaiter *w = waiters; w; w = w->next) {
            if (sleep_before(w, pick, late)) pick = w;
        }
    }
    if (pick) ((WeirSleep *)pick->p)->due = 1;
    return pick;
}

// Every thread inside threaded `par`s is blocked and none can go on: a timer in flight due before
// every sleep completes (`timer_fire`), else the earliest sleep falls due and is woken
// (`sleep_fire`), or with none the run ends as the interpreter's `inconclusive deadlock`. 1 when
// the caller's own wait is over.
static int deadlock_check(void) {
    int64_t n = 0;
    for (WeirWaiter *w = waiters; w; w = w->next, n++) {
        if (!waiter_ready(w)) continue;
        // A reaper that waited for the others to stop: none has told it.
        if (w->kind == WAIT_REAP && !waiter_ready_now(w)) {
            if (w == my_waiter) return 1;
            waiter_wake(w);
        }
        return 0;
    }
    if (n == 0 || n != live_threads) return 0;
    // A completion wakes the waiters it readies (`inflight_complete`'s `rt_wake`); one that
    // readies none leaves every thread blocked, so the next timer completes too.
    while (timer_fire(sleep_next())) {
        if (my_waiter && waiter_ready(my_waiter)) return 1;
        for (WeirWaiter *w = waiters; w; w = w->next) {
            if (waiter_ready(w)) return 0;
        }
    }
    WeirWaiter *due = sleep_fire(0);
    if (!due) weir_rt_deadlock();
    if (due == my_waiter) return 1;
    waiter_wake(due);
    return 0;
}

// Under the runtime lock, on a real backend, where a branch has no thread (`par_missing`): ends the run
// once every thread waits for one that only such a branch might still let go on. A lock's holder may
// be a thread of C's, and a device's op ends by itself, so a wait for either is none.
static void starved_check(void) {
    if (!__atomic_load_n(&par_missing, __ATOMIC_SEQ_CST) || __atomic_load_n(&dev_live_total, __ATOMIC_SEQ_CST)) return;
    int64_t n = 0;
    for (WeirWaiter *w = waiters; w; w = w->next) {
        if ((w->kind != WAIT_NEXT && w->kind != WAIT_JOIN) || waiter_ready(w)) return;
        n++;
    }
    if (n != live_threads) return;
    for (WeirSlotsRt *rt = live_tables; rt; rt = rt->live_next) {
        if (__atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST)) return;
        for (WeirShard *s = shards_of(rt); s; s = shard_next(s)) {
            if (shard_len(s)) return;
        }
    }
    weir_rt_deadlock();
}

// Under the runtime lock, on a real backend: the earliest deadline (monotonic ns) of a timer in
// flight that reached no worker and is neither woken nor cancelled, which only time completes, kept
// in its `pend.y` (`dev_submit_unattached`); INT64_MAX when none waits. One already past, reached
// since the caller applied what was due, ends its wait at once.
static int64_t park_due(void) {
    int64_t at = INT64_MAX;
    if (!__atomic_load_n(&unattached_timers, __ATOMIC_SEQ_CST)) return at;
    for (WeirSlotsRt *rt = live_tables; rt; rt = rt->live_next) {
        for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) {
            const WeirSlot *s = slot_at(rt, j - 1);
            if (dev_timer(s->pend.op) && !__atomic_load_n(&s->loopback, __ATOMIC_RELAXED) && !s->woken &&
                !s->cancel && s->pend.y < at) {
                at = s->pend.y;
            }
        }
    }
    return at;
}

// A reaper on a real backend's threaded `par` waits in `block_on` as a sleeper of its table, as
// one napping in `reap_nap` does: counted in `sleepers`, on the `sleeping` list, chosen by a push
// past what an idle owner takes next or by the table going quiet (`next_notify`), and then it
// answers 1 to run that work before any op completed. Decision 11702: a timed park that reached
// no worker completes only once woken, and its waker may be a task queued meanwhile. The
// simulator's reaper waits as the interpreter's `ReapWait` does, for a completion alone.
static inline int reap_sleeps(void) {
    return dev_real && par_mode && !serial_me;
}

// `par_mode` in the one branch of a `par`, on a real backend, while no other thread runs the program:
// so nobody gives this one work and only a completion does, for which it need not lie down as a
// sleeper.
enum { PAR_ALONE = 2 };

// Blocks under the lock until the condition `kind`/`p`/`need` names holds. A serialised thread
// hands the run token over first and goes on once it holds it again with the condition met; with
// `to`, it hands the token to that thread even where the condition holds. A thread of a
// real backend's threaded `par` returns by `until` on the monotonic clock whatever holds
// (`next_until`). The choice made of it, or 0, which a thread that is not serialised has to take up
// (`duty_add`).
static uint64_t block_giving(WeirWait kind, void *p, int64_t need, WeirSerial *to, int64_t until) {
    WeirWaiter me = {.kind = kind, .p = p, .need = need, .next = waiters, .worker = dev_w};
    if (!to && waiter_ready(&me)) return 0;
    pthread_cond_init(&me.cond, NULL);
    WeirWaiter *outer = my_waiter;
    my_waiter = &me;
    me.pprev = &waiters;
    if (waiters) waiters->pprev = &me.next;
    waiters = &me;
    if (kind == WAIT_NEXT) side_link(&((WeirShard *)p)->rt->sleeping, &me);
    if (kind == WAIT_REAP && reap_sleeps()) side_link(&((WeirSlotsRt *)p)->sleeping, &me);
    if (kind == WAIT_LOCK) side_link(lock_bucket(p), &me);
    WeirWaiter *outer_serial = serial_me ? serial_me->w : NULL;
    if (serial_me) serial_me->w = &me;
    if (to) serial_hand(to);
    for (;;) {
        int ready = waiter_ready(&me);
        if (serial_me) {
            if (ready && !serial_token) serial_token = serial_me; // a real device left it free
            if (serial_token == serial_me) {
                if (ready) break;
                serial_pass();
                if (serial_token == serial_me) continue; // its own sleep fell due
            }
        } else if (ready) {
            break;
        }
        if (until != INT64_MAX && weir_dev_now() >= until) break;
        if (dev_real) starved_check();
        if (dev_w >= 0) {
            dev_pump(until); // a thread with a worker waits in the kernel, and its completions wake it
        } else {
            if (!dev_real && deadlock_check()) continue;
            if (unattached_apply()) {
                rt_wake();
                continue;
            }
            int64_t due = dev_real ? park_due() : INT64_MAX;
            if (until < due) due = until;
            if (due == INT64_MAX) {
                rt_wait_on(&me.cond);
            } else {
                struct timespec at = {(time_t)(due / 1000000000), (long)(due % 1000000000)};
                (void)rt_wait_until(&me.cond, &at); // a timer that fell due is applied above
            }
        }
    }
    if (serial_me) serial_me->w = outer_serial;
    side_unlink(&me);
    *me.pprev = me.next;
    if (me.next) me.next->pprev = me.pprev;
    my_waiter = outer;
    pthread_cond_destroy(&me.cond);
    return me.choice;
}

static void block_on(WeirWait kind, void *p, int64_t need) {
    (void)block_giving(kind, p, need, NULL, INT64_MAX);
}

// A slot index from the table's free list, else a new one at the end of `t`'s state `rt`. A chunk
// is taken through the table's backing pair (src/layout.rs `slot_chunk`) where the doubling array
// grew, outside the runtime lock (a user backing's clause runs); a thread that finds the chunk
// taken meanwhile by another gives its own back. Under one shard (a sequential program,
// `--sequential-par`) every freed slot is reused first, so the chunks are the ones the
// interpreter takes for the table's peak of slots in use.
static int64_t slot_grow(WeirSlots *t, WeirSlotsRt *rt) {
    for (;;) {
        rt_enter();
        if (rt->free_head) {
            int64_t j = rt->free_head - 1;
            rt->free_head = slot_at(rt, j)->next_free;
            rt_leave();
            return j;
        }
        int64_t i = rt->len;
        int c = i < 8 ? 0 : 64 - __builtin_clzll((uint64_t)i >> 3);
        if (rt->chunk[c]) {
            __atomic_store_n(&rt->len, i + 1, __ATOMIC_RELEASE);
            rt_leave();
            return i;
        }
        rt_leave();
        size_t bytes = (size_t)(c == 0 ? 8 : chunk_base(c)) * sizeof(WeirSlot);
        WeirSlot *p = (WeirSlot *)slots_backing(t, NULL, bytes);
        rt_enter();
        if (!rt->chunk[c]) {
            __atomic_store_n(&rt->chunk[c], p, __ATOMIC_RELEASE);
            p = NULL;
        }
        rt_leave();
        if (p) slots_backing(t, p, bytes);
    }
}

// A slot of `t` in state `state` (EMPTY: a key, `slot_new`; GROUP: a group, `slot_group`), named
// by `out`: a freed slot of this thread's shard, else one `slot_grow` finds. A group's count and
// cancel flag start clear.
static void slot_make(WeirSlots *t, WeirWaker *out, int64_t state) {
    WeirSlotsRt *rt = rt_of(t);
    WeirShard *me = my_shard(rt);
    int64_t i;
    if (me->free_head) {
        i = me->free_head - 1;
        me->free_head = slot_at(rt, i)->next_free;
        me->free_len--;
    } else {
        i = slot_grow(t, rt);
    }
    WeirSlot *s = slot_at(rt, i);
    // One global counter: `slot_take_parked` takes the oldest slot, the interpreter's table order.
    int64_t g = __atomic_add_fetch(&slot_gen, 1, __ATOMIC_RELAXED);
    s->cont = NULL;
    __atomic_store_n(&s->group, 0, __ATOMIC_RELAXED);
    if (state == SLOT_GROUP) {
        __atomic_store_n(&s->group_live, 0, __ATOMIC_RELAXED);
        __atomic_store_n(&s->cancel, 0, __ATOMIC_RELAXED);
    }
    slot_set(s, g, state);
    out->slot = i;
    out->gen = g;
}

void weir_rt_slot_new(WeirSlots *t, WeirWaker *out) {
    slot_make(t, out, SLOT_EMPTY);
}

// Labels (`slot_label`, systems.md §21.12). Continuation `k` enters the table from this thread:
// it takes the thread's label, kept by frame when it is not 0.
static void label_in(WeirSlotsRt *rt, WeirFrame *k) {
    int64_t l = my_shard(rt)->label;
    if (!l) return;
    rt_enter();
    if (rt->nlabelled == rt->labelled_cap) {
        rt->labelled_cap = rt->labelled_cap ? rt->labelled_cap * 2 : 16;
        rt->labelled = (WeirLabelled *)realloc(rt->labelled, (size_t)rt->labelled_cap * sizeof(WeirLabelled));
        if (!rt->labelled) abort();
    }
    rt->labelled[rt->nlabelled] = (WeirLabelled){k, l};
    __atomic_store_n(&rt->nlabelled, rt->nlabelled + 1, __ATOMIC_RELEASE);
    rt_leave();
}

// The label of continuation `k` of the table, under the runtime lock; `take`: it leaves the table.
static int64_t label_of(WeirSlotsRt *rt, const WeirFrame *k, int take) {
    for (int64_t j = 0; j < rt->nlabelled; j++) {
        if (rt->labelled[j].k != k) continue;
        int64_t l = rt->labelled[j].label;
        if (take) {
            rt->labelled[j] = rt->labelled[rt->nlabelled - 1];
            __atomic_store_n(&rt->nlabelled, rt->nlabelled - 1, __ATOMIC_RELEASE);
        }
        return l;
    }
    return 0;
}

// Continuation `k` leaves the table for this thread, which takes its label.
static void label_out(WeirSlotsRt *rt, const WeirFrame *k) {
    int64_t l = 0;
    if (__atomic_load_n(&rt->nlabelled, __ATOMIC_ACQUIRE)) {
        rt_enter();
        l = label_of(rt, k, 1);
        rt_leave();
    }
    my_shard(rt)->label = l;
}

// `slot_label`: this thread's label is `l` from now on; answers the one it was.
int64_t weir_rt_slot_label(WeirSlots *t, int64_t l) {
    WeirShard *me = my_shard(rt_of(t));
    int64_t old = me->label;
    me->label = l;
    return old;
}

// `slot_killed`: whether `slot_kill` ended this thread's label.
uint8_t weir_rt_slot_killed(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    int64_t l = my_shard(rt)->label;
    uint8_t dead = 0;
    rt_enter();
    for (int64_t j = 0; j < rt->nkilled && !dead; j++) dead = rt->killed[j] == l;
    rt_leave();
    return dead;
}

// In a group word, of a task's header and of the slot it waits in: a `shield` covers the task's
// suspension, so a cancel of the group does not reach it (R-Device clause 16). The cancel's scan
// compares whole words, so it passes such a slot over.
#define GROUP_SHIELDED ((int64_t)1 << 30)

// Whether the group whose word is `gw` (0: none, and then no fence) was cancelled, read after a
// seq_cst fence that follows the park's or submit's publication: `group_cancel_locked` stores a
// group's flag, then fences, then scans the slots, so of a park or submit racing a cancel of its
// task's group either the scan sees the slot published, or this read sees the flag (R-Device
// clause 15). The group's slot is live while its task is parked; a slot it reached since, freed
// and reused, answers some other group's flag, or an op's, and what the caller then does is guarded
// by the waker's generation: the task ran on, so its own waker is stale and names nothing.
static int group_cancel_seen(WeirSlotsRt *rt, int64_t gw) {
    if (!gw || gw & GROUP_SHIELDED) return 0;
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    return __atomic_load_n(&slot_at(rt, gw - 1)->cancel, __ATOMIC_RELAXED) != 0;
}

void weir_rt_slot_cancel(WeirSlots *t, const WeirWaker *w);
uint8_t weir_rt_slot_wake(WeirSlots *t, const WeirWaker *w);

static int64_t group_word(const WeirFrame *k, const WeirFrame *body, int64_t goff);

// Parking and waking move a slot's state by compare-and-swap with no runtime lock (decision
// 626): of a park and a wake racing on an EMPTY slot, one swap wins and the other
// retries against what it left (PARKED or NOTIFIED). The thread whose swap takes a slot out of
// PARKED or NOTIFIED owns it, frees it to its own shard and readies the continuation; `parked`
// moves after the swap, so it may lag a racing park or wake as a query made just before it would.
// `group` (`weir_rt_slot_park_group`, -1 for none) is the group word stored in the slot, which
// the swap publishes, of a task a clause parks in a program with groups.
static inline __attribute__((always_inline)) void slot_park_in(WeirSlots *t, const WeirWaker *w,
                                                                 WeirFrame *k, int64_t group) {
    WeirSlotsRt *rt = rt_of(t);
    int64_t i = slot_key(rt, w);
    if (i < 0) rt_halt("park with a stale waker");
    WeirSlot *s = slot_at(rt, i);
    label_in(rt, k);
    s->cont = k;
    if (group >= 0) __atomic_store_n(&s->group, (int32_t)group, __ATOMIC_RELAXED);
    if (slot_cas(s, w->gen, SLOT_EMPTY, SLOT_PARKED)) {
        __atomic_add_fetch(&rt->parked, 1, __ATOMIC_SEQ_CST);
        // A task of a cancelled group parks in a clause: readied at once, as the cancel readies
        // one parked before it; a wake or the cancel's own that came first wins the slot instead.
        if (group > 0 && group_cancel_seen(rt, group)) (void)weir_rt_slot_wake(t, w);
    } else if (slot_cas(s, w->gen, SLOT_NOTIFIED, SLOT_FREE)) {
        slot_free(rt, my_shard(rt), i);
        ready_push(rt, k, 0);
    } else {
        rt_halt("park with a stale waker");
    }
}

// A park with no group test: a program with no group, or a `finally`'s park, which parks what it
// took from the table after any cancel plainly (`weir_rt_slot_mark` first where groups are), as
// `std::sim`'s worlds park every readied task, which a test would ready again forever.
void weir_rt_slot_park(WeirSlots *t, const WeirWaker *w, WeirFrame *k) {
    slot_park_in(t, w, k, -1);
}

// A clause's park in a program with groups: the slot keeps the group word of `k`'s task
// (`weir_rt_slot_mark`'s, stored while the parker owns `k`), and a task of a cancelled group is
// readied at once.
void weir_rt_slot_park_group(WeirSlots *t, const WeirWaker *w, WeirFrame *k, WeirFrame *body,
                             int64_t goff) {
    slot_park_in(t, w, k, group_word(k, body, goff));
}

uint8_t weir_rt_slot_wake(WeirSlots *t, const WeirWaker *w) {
    WeirSlotsRt *rt = rt_of(t);
    int64_t i = slot_key(rt, w);
    if (i < 0) return 0;
    WeirSlot *s = slot_at(rt, i);
    for (;;) {
        int64_t tag = slot_tag(s);
        if (tag == tag_of(w->gen, SLOT_PARKED)) {
            if (!slot_cas(s, w->gen, SLOT_PARKED, SLOT_FREE)) continue;
            WeirFrame *k = s->cont;
            __atomic_sub_fetch(&rt->parked, 1, __ATOMIC_SEQ_CST);
            slot_free(rt, my_shard(rt), i);
            ready_push(rt, k, 0);
            return 1;
        }
        if (tag == tag_of(w->gen, SLOT_INFLIGHT)) return park_wake(s, w->gen);
        // EMPTY races with a park and a lock-free submit; any other state takes no notification.
        if (tag != tag_of(w->gen, SLOT_EMPTY) || slot_cas(s, w->gen, SLOT_EMPTY, SLOT_NOTIFIED)) return 0;
    }
}

// `ready_push` by a thread that goes on to its next `slot_next` at once, so that it hires nobody (`WeirCrew`):
// what was behind `k` had a worker hired as it was queued.
static void ready_next(WeirSlotsRt *rt, WeirFrame *k) {
    WeirShard *me = my_shard(rt);
    ready_told(rt, me, shard_push(me, k, 0));
}

// A spawned task has no worker whose ring completes its ops yet, so it is handed to a sleeping
// thread when there is one, which runs it on its own ring (decision 1740): queued on the
// spawner's shard, it would be taken back by the spawner before the sleeper it woke could steal
// it. Otherwise it is queued here. The first read of `sleepers` is a hint: a sleeper it misses
// finds the queued task through `ready_push`'s notify. A task that puts itself back has run here,
// and stays, as a woken one does.
void weir_rt_slot_push_ready(WeirSlots *t, WeirFrame *k) {
    WeirSlotsRt *rt = rt_of(t);
    label_in(rt, k);
    // A task that suspended (its state is no start's) puts itself back.
    if (!dev_real && k->state) my_shard(rt)->yields++;
    if (__atomic_load_n(&rt->sleepers, __ATOMIC_RELAXED) > 0 && (!k->state || !dev_real || serial_me) &&
        next_notify(rt, my_shard(rt), k, 0)) {
        return;
    }
    if (!k->state) {
        ready_push(rt, k, 0);
        return;
    }
    ready_next(rt, k);
}

// What `slot_next` found (`SLOT_NEXT_*` in lower/walk/slots.rs): a ready continuation, now in hand;
// none ready and none running; none ready while some run, so the caller waits for one of them.
enum { NEXT_NONE = 0, NEXT_TAKEN = 1, NEXT_WAIT = 2 };

// How long a lone continuation keeps its place on a busy shard before a thief takes it: longer than
// a task that sends and then waits needs to reach its worker's `slot_next`, shorter than the wake
// that brought the thief. The three are measured in bench/ring/results.md.
enum { GRACE_NS = 500 };
// The longest a watcher sleeps, and how many looks in a row that meet no lone continuation end its
// watch.
enum { WATCH_NS = 50000, WATCH_LOOKS = 16 };
// The lone continuations one look tells apart; it takes the next at once.
enum { LONE_MAX = 16 };

static inline void cpu_relax(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#elif defined(__aarch64__)
    __asm__ __volatile__("yield");
#endif
}

// A thread that owns a device worker lies down to nap (`next_nap`, `reap_nap`): from here on others
// may choose it. Its bit in `napping` says no more than that it naps, for who looks for a sleeper;
// whether it may be chosen is in its word alone.
static void nap_begin(WeirSlotsRt *rt, WeirShard *me) {
    __atomic_store_n(&me->idle, 1, __ATOMIC_SEQ_CST);
    __atomic_store_n(&me->nap_worker, dev_w, __ATOMIC_RELAXED);
    __atomic_add_fetch(&rt->sleepers, 1, __ATOMIC_SEQ_CST);
    __atomic_store_n(&me->choice, NAP_OPEN, __ATOMIC_SEQ_CST);
    __atomic_or_fetch(&rt->napping[me->idx / 64], (uint64_t)1 << (me->idx % 64), __ATOMIC_SEQ_CST);
}

// Between two looks of a nap: takes up the choice made of it, and may be chosen again.
static void nap_choice(WeirShard *me) {
    if (__atomic_load_n(&me->choice, __ATOMIC_SEQ_CST) == NAP_OPEN) return;
    duty_add(me, __atomic_exchange_n(&me->choice, NAP_OPEN, __ATOMIC_SEQ_CST));
}

// The nap is over, and with it who may choose the thread: the last choice made of it is its own.
static void nap_end(WeirSlotsRt *rt, WeirShard *me) {
    if (__atomic_load_n(&me->due_at, __ATOMIC_RELAXED)) me->due_seen = -1; // as `due_done`
    __atomic_store_n(&me->idle, 0, __ATOMIC_SEQ_CST);
    duty_add(me, __atomic_exchange_n(&me->choice, NAP_NONE, __ATOMIC_SEQ_CST));
    __atomic_and_fetch(&rt->napping[me->idx / 64], ~((uint64_t)1 << (me->idx % 64)), __ATOMIC_SEQ_CST);
    __atomic_sub_fetch(&rt->sleepers, 1, __ATOMIC_SEQ_CST);
}

// The oldest continuation of `s`, whose oldest is at place `at`, once it has kept that place.
static WeirFrame *steal_at(WeirShard *s, WeirShard *me, uint64_t at) {
    uint64_t now;
    if (!shard_oldest(s, &now) || now != at || !shard_stealable(s)) return NULL;
    return shard_steal(s, me, STEAL_MAX);
}

// Completes one timer that is overdue on another's worker, for a thread with nothing to run, which
// takes its continuation as its own; whether there was one. One, so that others find the next beside
// it: it tells of them as it goes on (`timers_told`). Not of an owner in the kernel, which wakes it
// for that: the task would move for nothing. The op itself stays its owner's: its key names nothing
// from here on, and its owner asks the kernel to cancel it at its next pump. Of the two that may
// complete it the worker's lock lets the first. Not while a timer of its own is over, which its next
// pump finds.
static int timers_take(WeirSlotsRt *rt, WeirShard *me) {
    int64_t now = 0, own = __atomic_load_n(&me->due_at, __ATOMIC_RELAXED);
    WeirFrame *k = NULL;
    if (own && own <= (now = weir_dev_now())) return 0;
    for (WeirShard *s = timed_of(rt); s && !k; s = s->next_timed) {
        for (int64_t at; !k && s != me && (at = __atomic_load_n(&s->due_at, __ATOMIC_SEQ_CST));) {
            if (at + DUE_NS > now && at + DUE_NS > (now = weir_dev_now())) break;
            if (__atomic_load_n(&s->idle, __ATOMIC_SEQ_CST)) break;
            WeirDue d = {0, 0, 0};
            // Read while the deadline is on the heap: once it is off, the slot may be another op's, which
            // has no worker yet.
            int w = -1;
            pthread_mutex_lock(&s->lock);
            if (s->ntimers && s->timers[0].at + DUE_NS <= now) {
                w = __atomic_load_n(&slot_at(rt, s->timers[0].idx)->dev_worker, __ATOMIC_ACQUIRE);
                if (!__atomic_load_n(&dev_workers[w].pumps, __ATOMIC_RELAXED)) d = due_remove(rt, s, 0);
            }
            pthread_mutex_unlock(&s->lock);
            if (!d.at) break;
            WeirSlot *t = slot_at(rt, d.idx);
            DevWorker *dw = &dev_workers[w];
            pthread_mutex_lock(&dw->lock);
            if (slot_tag(t) == tag_of(d.gen, SLOT_INFLIGHT)) {
                int64_t key = t->dev_key;
                dw->keys[key].rt = NULL;
                (void)dev_queue_cancel(dw, w, key);
                k = slot_finish(rt, d.idx, 1, 0);
            }
            pthread_mutex_unlock(&dw->lock);
            if (k) slot_ready(rt, d.idx, k);
        }
    }
    if (!k) return 0;
    me->due_seen = -1;
    if (__atomic_load_n(&reap_waiters, __ATOMIC_SEQ_CST) > 0) { // as `dev_apply_batch`
        rt_enter();
        rt_wake();
        rt_leave();
    }
    return 1;
}

// This thread goes on with a continuation, the first of its own timers in flight due at `due` (0:
// none), which it did not know when it last did, or it slept meanwhile: a timer that an owner may
// compute past needs a sleeper that looks in time, or one is chosen for it, once.
__attribute__((noinline)) static void timers_told(WeirSlotsRt *rt, WeirShard *me, int64_t due) {
    me->due_seen = due;
    int64_t keep = __atomic_load_n(&rt->keep_at, __ATOMIC_SEQ_CST);
    if (keep == KEEP_TOLD || !timers_unkept(rt)) return;
    if (!next_sleepers(rt)) {
        hire(rt, 1);
        return;
    }
    if (!__atomic_compare_exchange_n(&rt->keep_at, &keep, KEEP_TOLD, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) return;
    // With nobody to choose, each that sleeps from here on looks at the timers first.
    keep = KEEP_TOLD;
    if (!next_choose(rt, me, NULL, CHOICE_ANY)) {
        __atomic_compare_exchange_n(&rt->keep_at, &keep, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    }
}

// `next_take` for a thread about to sleep, on a real backend's threaded `par`. With none of its own
// it goes first where it was chosen for, so that two that were chosen do not take each other's: what
// it was woken for has kept its place for as long as the wake took. Else the only continuation of a
// shard whose owner runs a task is the owner's next, and taking it moves a chain of messages from
// cache to cache: such a one is taken only where it keeps its place for `GRACE_NS` (with `grace`),
// and else left. `left` tells that one was, or that a batch may have gone past the look.
static WeirFrame *next_look(WeirShard *me, int grace, int *left) {
    struct {
        WeirShard *s;
        uint64_t at;
    } lone[LONE_MAX];
    int n = 0;
    WeirSlotsRt *rt = me->rt;
    uint32_t on = __atomic_load_n(&rt->batches_on, __ATOMIC_SEQ_CST);
    WeirFrame *k = shard_len(me) > 0 ? shard_pop(me) : NULL;
    if (!k && me->duty & CHOICE_SHARD && choice_waits(rt, me->duty)) {
        WeirShard *s = choice_shard(rt, me->duty);
        if (s != me) k = shard_steal(s, me, STEAL_MAX);
    }
    // The newest come first, and those past the bitmap are.
    WeirShard *past = shards_of(rt);
    uint64_t bits = 0;
    for (int w = 0; !k;) {
        WeirShard *s;
        if (past && past->idx >= SHARD_BITS) {
            s = past;
            past = shard_next(past);
        } else if (bits) {
            s = __atomic_load_n(&rt->by_idx[(w - 1) * 64 + __builtin_ctzll(bits)], __ATOMIC_ACQUIRE);
            bits &= bits - 1;
        } else if (w < SHARD_WORDS) {
            bits = __atomic_load_n(&rt->nonempty[w++], __ATOMIC_SEQ_CST);
            continue;
        } else {
            break;
        }
        if (!s || s == me || !shard_stealable(s)) continue;
        if (shard_len(s) == 1 && n < LONE_MAX) {
            lone[n].s = s;
            n += !grace || shard_oldest(s, &lone[n].at);
            *left = 1;
            continue;
        }
        k = shard_steal(s, me, STEAL_MAX);
    }
    if (!k && grace && n) {
        for (int64_t end = weir_dev_now() + GRACE_NS; weir_dev_now() < end;) {
            for (int i = 0; i < 8; i++) cpu_relax();
        }
        for (int i = 0; !k && i < n; i++) k = steal_at(lone[i].s, me, lone[i].at);
    }
    if (!k && timed_of(rt) && timers_take(rt, me)) k = shard_pop(me);
    if (__atomic_load_n(&rt->batches_off, __ATOMIC_SEQ_CST) != on) *left = 1;
    return k;
}

// The watch of a table is over for this thread, which kept it. Invariant: `watch` goes to 0 only
// here, and the thread owes what a push told nobody of because it read 1 (`lone_watched`): it looks
// again, or passes that on where it leaves (`duty_end`).
static void watch_end(WeirSlotsRt *rt, WeirShard *me) {
    __atomic_store_n(&rt->watch, 0, __ATOMIC_SEQ_CST);
    duty_add(me, CHOICE_ANY);
}

// A thread's part in its table's watch, between its looks in one `slot_next`.
typedef struct WeirWatch {
    int on;    // it is the watcher
    int looks; // in a row that left nothing
    int64_t keep; // the `keep_at` it set, by which it looks for overdue timers; 0: none
} WeirWatch;

// The thread looks for overdue timers no more by the time it said. It owes what that covered.
static void keep_end(WeirSlotsRt *rt, WeirShard *me, WeirWatch *w) {
    int64_t mine = w->keep;
    w->keep = 0;
    if (mine && __atomic_compare_exchange_n(&rt->keep_at, &mine, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
        duty_add(me, CHOICE_ANY);
    }
}

// Before the thread sleeps: it looks by the time the first timer of a computing owner is overdue,
// where no other does so. One that was told, or did so already, goes by every timer, so that an owner
// that runs a task now and then does not choose one each time. Read again once it said so: an owner
// that runs since goes by it.
static void keep_begin(WeirSlotsRt *rt, WeirWatch *w) {
    int64_t keep = __atomic_load_n(&rt->keep_at, __ATOMIC_SEQ_CST);
    int all = keep == KEEP_TOLD || (w->keep && keep == w->keep);
    if (w->keep) __atomic_compare_exchange_n(&rt->keep_at, &w->keep, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    w->keep = 0;
    for (int64_t at; (at = timers_overdue_at(rt, all)) != 0;) {
        // One that is overdue as the thread has just looked is its owner's, who is about to have it.
        int64_t now = weir_dev_now();
        if (at < now) at = now + DUE_NS;
        keep = __atomic_load_n(&rt->keep_at, __ATOMIC_SEQ_CST);
        if (keep > KEEP_TOLD && keep <= at) return;
        if (__atomic_compare_exchange_n(&rt->keep_at, &keep, at, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) w->keep = at;
    }
    int64_t told = KEEP_TOLD;
    __atomic_compare_exchange_n(&rt->keep_at, &told, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
}

// When a thread whose look took nothing, and left a lone continuation or not, looks again at the
// latest (monotonic ns): the watcher in `WATCH_NS`, any other when it is woken (INT64_MAX); 0: at
// once. Invariant: a thread that leaves a lone continuation finds `watch` set or sets it. A choice is
// served where one watches, who looks at every shard before the watch ends and once it has; else
// as `duty_served` says.
static int64_t next_until(WeirSlotsRt *rt, WeirShard *me, WeirWatch *w, int left) {
    int32_t none = 0;
    if (left) {
        w->looks = 0;
        if (!w->on) {
            w->on = __atomic_compare_exchange_n(&rt->watch, &none, 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        }
    } else if (w->on && ++w->looks == WATCH_LOOKS) {
        w->on = 0;
        watch_end(rt, me);
        return 0;
    }
    if (timed_of(rt)) keep_begin(rt, w);
    if (!duty_served(rt, me)) return 0;
    int64_t keep = w->keep ? w->keep : INT64_MAX, on = w->on ? weir_dev_now() + WATCH_NS : INT64_MAX;
    return keep < on ? keep : on;
}

static WeirFrame *next_locked(WeirSlotsRt *rt, WeirShard *me, int64_t *inflight);
static int listed_land(WeirSlotsRt *rt);

// Under the runtime lock: a thread that found none ready beside a task that runs has the simulated
// device complete what it can with no time passing (core.md §4 *device*), as one of a real backend
// pumps its worker before it lies down. The continuation it finds then, or null.
static WeirFrame *next_land(WeirSlotsRt *rt, WeirShard *me) {
    return !dev_real && listed_land(rt) ? next_take(me) : NULL;
}

// `slot_next`'s sleep on a thread that owns a device worker (decision 1240), with no lock: the
// thread's word is open and its bit set in its table's `napping` bitmap before each scan, so a push the scan misses
// finds it there (`next_notify`), and it pumps its own worker between scans (`dev_pump_idle`). Only
// `next_notify` and its own completions can make it ready: its queue grows by its own pushes and
// by what a `slot_push_ready` hands it, which notifies it. A waker gives it a
// choice, which the thread takes up before it may be chosen again and looks. The continuation it took,
// or null when the table is quiet, with the in-flight count read with that answer in `inflight`. While a
// branch has no thread it waits as `next_locked` does, where `starved_check` counts it: who says so
// then chooses each that naps, and one that lies down since reads it.
static WeirFrame *next_nap(WeirSlotsRt *rt, WeirShard *me, int64_t *inflight) {
    int missing = 0;
    WeirFrame *k = NULL;
    WeirWatch watch = {0, 0, 0};
    nap_begin(rt, me);
    for (;;) {
        int left = 0;
        k = next_look(me, 1, &left);
        // Asked though it left one, whose owner may have run it since: the finisher of a table gone
        // quiet wakes every thread but itself, and a steal that found nothing makes this one that.
        if (k || table_quiet(rt, inflight)) break;
        missing = __atomic_load_n(&par_missing, __ATOMIC_SEQ_CST) != 0;
        if (missing) break;
        int64_t until = next_until(rt, me, &watch, left);
        if (until) {
            dev_pump_idle(me, until);
            me->due = TURN_TAKES;
        }
        nap_choice(me);
    }
    nap_end(rt, me);
    if (watch.on) watch_end(rt, me);
    keep_end(rt, me, &watch);
    return missing ? next_locked(rt, me, inflight) : k;
}

// `next_nap` for a thread of a real backend's threaded `par` with no device worker, which waits on
// its condition variable under the runtime lock (`block_giving`). It looks with a grace before it
// takes the lock, and again under it, counted, so that a push the second look misses chooses it.
static WeirFrame *next_locked(WeirSlotsRt *rt, WeirShard *me, int64_t *inflight) {
    WeirWatch watch = {0, 0, 0};
    for (;;) {
        int left = 0;
        WeirFrame *k = next_look(me, 1, &left);
        int quiet = 0;
        if (!k) {
            rt_enter();
            __atomic_add_fetch(&rt->locked_sleepers, 1, __ATOMIC_SEQ_CST);
            __atomic_add_fetch(&rt->sleepers, 1, __ATOMIC_SEQ_CST);
            __atomic_store_n(&me->idle, 1, __ATOMIC_SEQ_CST);
            left = 0;
            k = next_look(me, 0, &left);
            quiet = !k && table_quiet(rt, inflight);
            int64_t until = k || quiet ? 0 : next_until(rt, me, &watch, left);
            if (until) duty_add(me, block_giving(WAIT_NEXT, me, 0, NULL, until));
            __atomic_store_n(&me->idle, 0, __ATOMIC_SEQ_CST);
            __atomic_sub_fetch(&rt->sleepers, 1, __ATOMIC_SEQ_CST);
            __atomic_sub_fetch(&rt->locked_sleepers, 1, __ATOMIC_SEQ_CST);
            rt_leave();
        }
        if (k || quiet) {
            if (watch.on) watch_end(rt, me);
            keep_end(rt, me, &watch);
            return k;
        }
    }
}

// The next serialised thread that can go on, in creation order and round, but for those that wait
// for a continuation of table `rt`, as this one could, and for a branch that has not begun and
// asks the scheduler for nothing first (the interpreter's `next_beside`), or null: such a branch
// might never give the token back, and spin until a task of `rt` ends. Under the runtime lock.
static WeirSerial *serial_beside(const WeirSlotsRt *rt) {
    for (WeirSerial *s = serial_me;;) {
        s = s->next ? s->next : serial_head;
        if (s == serial_me) return NULL;
        const WeirWaiter *w = s->w;
        if (s->kernel || (w && w->kind == WAIT_NEXT && ((const WeirShard *)w->p)->rt == rt)) continue;
        if (s->asks && (!w || waiter_ready(w))) return s;
    }
}

// The device's turn (core.md §4 *Device turn*), once a thread's table handed out `TURN_TAKES`
// continuations on end, on the simulator once as many tasks put themselves back: what a wake or a
// completion readied, or a task made, is progress there and takes no time. No thread waits while
// one is ready, and only a wait pumped its worker, moved the simulator's clock or handed the run
// token on: tasks that yield in a loop kept what they waited for from ever happening. No lock is
// held.
static void device_turn(WeirShard *me) {
    if (dev_real) dev_poll();
    else sim_turn();
    if (!me->open) me->gave = 1;
    me->open = serial_me != NULL;
    me->due = me->open || !dev_real ? 0 : TURN_TAKES;
    me->yields = 0;
}

// Whether the thread is to give the run token to one beside it before it takes a continuation, as
// a serialised one does from the first turn since the table was quiet, once between two taken (the
// interpreter's `Way`).
static inline int gives_way(const WeirShard *me) {
    return me->open && par_mode && me->gave != me->due;
}

// What a thread finds once its count is down (`due`): after the device's turn, a continuation
// that is held up elsewhere before its own; null for a thread that is to give way first.
__attribute__((noinline)) static WeirFrame *turn_take(WeirShard *me) {
    WeirFrame *k = NULL;
    if (!dev_real && me->due < 0) { // one was taken since the last `slot_next`
        me->due = 0;
        me->gave = 1;
    }
    if (dev_real ? !me->open || me->due <= -TURN_TAKES : me->yields >= TURN_TAKES) {
        device_turn(me);
        k = take_held(me);
    }
    return k || gives_way(me) ? k : next_take(me);
}

// The continuation a `slot_next` finds, or null. Invariant: while a thread finds continuations
// ready, each op on its worker is submitted, and each completion readied, within `TURN_TAKES` of
// them; a queue is first in, first out, so what is readied runs after what was queued before it.
static inline WeirFrame *next_find(WeirShard *me) {
    return __builtin_expect(me->due <= 0, 0) ? turn_take(me) : next_take(me);
}

// The table is quiet: a row of continuations taken ends.
static inline void row_ends(WeirShard *me) {
    me->due = dev_real ? TURN_TAKES : 0;
    me->open = 0;
    me->yields = 0;
}

// `k` is in the thread's hand.
static inline int64_t taken_next(WeirShard *me, WeirFrame *k) {
    if (__builtin_expect(me->duty != 0, 0)) duty_end(me->rt, me);
    int64_t due = __atomic_load_n(&me->due_at, __ATOMIC_RELAXED);
    if (__builtin_expect(due != me->due_seen, 0)) timers_told(me->rt, me, due);
    __atomic_store_n(&me->hand, k, __ATOMIC_RELAXED);
    me->due--;
    return NEXT_TAKEN;
}

// `slot_next` where the thread found none, or gives way first.
//
// A thread of a threaded `par` blocks until it takes a continuation or the table is quiet; the
// others answer at once. A shard's `hand` is read by `slot_drop` on other threads. On a threaded
// `par` the answer "none" carries the in-flight count read with it to the thread's next
// `slot_inflight` (`none_inflight`, decision 1740): an executor loop that reads the two one after
// the other decides to leave on "none ready, none running, none in flight", and a completion
// readied between its two reads (a continuation queued, the entry counted out of flight) made a
// worker see none and then zero and leave for good, until one thread served every connection.
__attribute__((noinline)) static int64_t next_wait(WeirSlotsRt *rt, WeirShard *me) {
    int64_t inflight = 0;
    WeirFrame *k = NULL;
    // One that is alone lies down only where a completion came between its two looks.
    if (par_mode == PAR_ALONE && !me->duty && table_quiet(rt, &inflight)) {
        row_ends(me);
        me->none_inflight = inflight;
        me->none_by = serial_me;
        return NEXT_NONE;
    }
    while (!k) {
        if (!par_mode) {
            if (table_quiet(rt, NULL)) {
                row_ends(me);
                return NEXT_NONE;
            }
            rt_enter();
            k = next_land(rt, me);
            rt_leave();
            if (!k) return NEXT_WAIT;
            break;
        }
        // A serialised thread waits in `block_on`, where it hands the run token over, and one of
        // the simulator's, whose clock no watcher's sleep moves, until it is woken.
        if (dev_real && !serial_me) {
            k = dev_w >= 0 && me->idx < SHARD_BITS ? next_nap(rt, me, &inflight) : next_locked(rt, me, &inflight);
            if (!k) {
                // Chosen since the table was quiet: a completion on another's worker readied one.
                if (me->duty) duty_end(rt, me);
                row_ends(me);
                me->none_inflight = inflight;
                me->none_by = serial_me;
                return NEXT_NONE;
            }
            break;
        }
        rt_enter();
        __atomic_add_fetch(&rt->locked_sleepers, 1, __ATOMIC_SEQ_CST);
        __atomic_add_fetch(&rt->sleepers, 1, __ATOMIC_SEQ_CST);
        __atomic_store_n(&me->idle, 1, __ATOMIC_SEQ_CST);
        // Counted first, then a scan of every shard: a push it misses notifies it (`next_notify`).
        // One that gives way waits first, though a continuation is ready (the interpreter's
        // `give_way`), but not on a quiet table: its last finisher has woken who sleeps, and
        // would wake no other.
        WeirSerial *to = gives_way(me) && shard_len(me) > 0 ? serial_beside(rt) : NULL;
        if (to) me->gave = me->due;
        uint32_t on = __atomic_load_n(&rt->batches_on, __ATOMIC_SEQ_CST);
        k = to ? NULL : next_take(me);
        int quiet = !k && !to && table_quiet(rt, &inflight);
        if (!k && !to && !quiet) k = next_land(rt, me);
        if (!k && !quiet && (serial_me || !look_again(rt, me, on))) {
            uint64_t choice = block_giving(WAIT_NEXT, me, 0, to, INT64_MAX);
            if (!serial_me) {
                duty_add(me, choice);
                k = next_take(me);
                quiet = !k && table_quiet(rt, &inflight);
            }
        }
        __atomic_store_n(&me->idle, 0, __ATOMIC_SEQ_CST);
        __atomic_sub_fetch(&rt->sleepers, 1, __ATOMIC_SEQ_CST);
        __atomic_sub_fetch(&rt->locked_sleepers, 1, __ATOMIC_SEQ_CST);
        rt_leave();
        if (quiet) {
            if (me->duty) duty_end(rt, me);
            row_ends(me);
            me->none_inflight = inflight;
            me->none_by = serial_me;
            return NEXT_NONE;
        }
        // A serialised one begins again, as the interpreter does: the threads beside it took
        // continuations of the same row meanwhile.
        if (!k) k = next_find(me);
    }
    return taken_next(me, k);
}

// The first `slot_next` of a thread of crew `crew_me`, on `rt`.
__attribute__((noinline)) static void crew_arrive(WeirSlotsRt *rt, WeirShard *me) {
    WeirCrew *c = crew_me;
    crew_me = NULL;
    rt_enter();
    if (!c->rt) {
        c->rt = rt;
        if (c->next < c->width) __atomic_store_n(&rt->crew, c, __ATOMIC_SEQ_CST);
    } else {
        c->coming--;
    }
    rt_leave();
    duty_add(me, CHOICE_ANY);
}

int64_t weir_rt_slot_next(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    WeirShard *me = my_shard(rt);
    if (__atomic_load_n(&me->hand, __ATOMIC_RELAXED)) rt_halt("`slot_next` with a continuation in hand");
    me->none_inflight = -1;
    if (__builtin_expect(crew_me != NULL, 0)) crew_arrive(rt, me);
    WeirFrame *k = next_find(me);
    return k ? taken_next(me, k) : next_wait(rt, me);
}

// The completion the device perform site resumed last on this thread reads: put here by the drive
// of a continuation holding one (`weir_rt_slot_drive`), or by a clause's own `resume`
// (`weir_rt_slot_hand`). `cancelled` is set only from that drive to the perform site's read
// (`weir_rt_slot_cancelled`), since a site resumed with no completion asks too.
static _Thread_local WeirCompletion taken;

// Completions held by their continuations (R-Device clause 7, the interpreter's `K::Complete`):
// from the `slot_take` that frees the op's entry until the continuation is driven, however
// often it is parked, queued, held in a `Queue` or moved to another thread meanwhile. A holder's
// header `slot` (zeroed at the frame's start) is -(index + 1) of its record here, which names
// the holder. Runtime memory, uncounted, under `held_lock`; a free record's `k` is null and its
// `val` links the next free one (index + 1).
typedef struct WeirHeld {
    WeirFrame *k;
    WeirCompletion c;
} WeirHeld;
static pthread_mutex_t held_lock = PTHREAD_MUTEX_INITIALIZER;
static WeirHeld *held;
static int64_t held_len, held_cap, held_free;

// `k` holds completion `c` from now on.
static void held_put(WeirFrame *k, WeirCompletion c) {
    pthread_mutex_lock(&held_lock);
    int64_t i = held_free - 1;
    if (i >= 0) {
        held_free = held[i].c.val;
    } else {
        if (held_len == held_cap) {
            held_cap = held_cap ? held_cap * 2 : 16;
            if (held_cap > INT32_MAX) abort();
            held = (WeirHeld *)realloc(held, (size_t)held_cap * sizeof(WeirHeld));
            if (!held) abort();
        }
        i = held_len++;
    }
    held[i] = (WeirHeld){k, c};
    pthread_mutex_unlock(&held_lock);
    k->slot = (int32_t)(-i - 1);
}

// Takes the completion `k` holds (its header `slot` negative) into `*c`.
static void held_take(WeirFrame *k, WeirCompletion *c) {
    int64_t i = -(int64_t)k->slot - 1;
    pthread_mutex_lock(&held_lock);
    if (i >= held_len || held[i].k != k) rt_halt("a held completion's record is gone");
    *c = held[i].c;
    held[i] = (WeirHeld){NULL, {0, held_free, 0}};
    held_free = i + 1;
    pthread_mutex_unlock(&held_lock);
    k->slot = 0;
}

// Takes the ready continuation. Its completion, if its op is done, moves from the op's entry,
// which is freed, to the continuation (`held_put`) until it is driven.
WeirFrame *weir_rt_slot_take(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    WeirShard *me = my_shard(rt);
    WeirFrame *k = me->hand;
    if (!k) rt_halt("`slot_take` with nothing taken");
    __atomic_store_n(&me->hand, NULL, __ATOMIC_RELAXED);
    taken = (WeirCompletion){0, 0, 0}; // a continuation without a completion takes none
    if (k->slot > 0) {
        int64_t i = k->slot - 1;
        WeirSlot *s = i < __atomic_load_n(&rt->len, __ATOMIC_ACQUIRE) ? slot_at(rt, i) : NULL;
        if (!s || slot_state(s) != SLOT_DONE || s->cont != k) {
            rt_halt("`slot_take` of a continuation whose completion entry is gone");
        }
        WeirCompletion c = s->done;
        // The completion of a sleep, or of a timed park nobody woke, carries nothing a cancel would
        // lose, so a request made by now takes it back: its own, its task's group's, the table's or
        // its label's.
        int sleep = s->once && !c.cancelled &&
                    (s->pend.op == WEIR_DEV_TIMEOUT || (s->pend.op == WEIR_DEV_PARK_TIMEOUT && !c.val));
        int64_t gw = sleep ? __atomic_load_n(&s->group, __ATOMIC_RELAXED) & ~GROUP_SHIELDED : 0;
        if (sleep && (__atomic_load_n(&s->cancel, __ATOMIC_ACQUIRE) || __atomic_load_n(&rt->cancel_all, __ATOMIC_ACQUIRE) ||
                      (gw && __atomic_load_n(&slot_at(rt, gw - 1)->cancel, __ATOMIC_ACQUIRE)))) {
            c = (WeirCompletion){0, 0, 1};
            sleep = 0;
        }
        slot_free(rt, me, i);
        label_out(rt, k);
        if (sleep && weir_rt_slot_killed(t)) c = (WeirCompletion){0, 0, 1};
        held_put(k, c);
        return k;
    }
    label_out(rt, k);
    return k;
}

// A frame header `slot` that names no completion but a group's join readied
// (`weir_rt_slot_group_join`): a `resume` of the continuation clears it and a `cancel` halts, as
// the interpreter's does (R-Device clause 15). Below every held record's -(index + 1).
enum { SLOT_JOINED = INT32_MIN };

// A `resume` (`cancel` 0) or `cancel` (1) of `k` by a handler holding a table, when `k`'s header
// `slot` is negative: the completion `k` holds goes to `taken` for its perform site, and a cancel
// halts, as the interpreter's does, since the op has happened (a send's bytes left, a made `Fd`
// exists) and a cancel would drop it (R-Device clause 7).
void weir_rt_slot_drive(WeirFrame *k, uint8_t cancel) {
    if (k->slot == SLOT_JOINED) {
        k->slot = 0;
        if (cancel) rt_halt("cancel of a group's join");
        return;
    }
    WeirCompletion c;
    held_take(k, &c);
    if (cancel) rt_halt("cancel of a completed op's continuation");
    taken = c;
}

// Takes one off a shard's running count without going below zero; false when it holds none.
static int running_dec(WeirShard *s, int64_t *left) {
    int64_t n = __atomic_load_n(&s->running, __ATOMIC_SEQ_CST);
    while (n > 0) {
        if (__atomic_compare_exchange_n(&s->running, &n, n - 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
            *left = n - 1;
            return 1;
        }
    }
    return 0;
}

// The thread's own count first; a thread that took nothing marks done one another thread took,
// as the interpreter's per-thread counts (decision 890) do: only their sum is the table's.
void weir_rt_slot_done(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    int64_t left = 0;
    WeirShard *me = my_shard(rt);
    int found = running_dec(me, &left);
    for (WeirShard *s = shards_of(rt); s && !found; s = shard_next(s)) found = running_dec(s, &left);
    if (!found) rt_halt("`slot_done` with nothing running");
    progress_bump();
    if (left == 0) quiet_notify(rt, me);
}

uint8_t weir_rt_slot_parked(WeirSlots *t) {
    return __atomic_load_n(&rt_of(t)->parked, __ATOMIC_SEQ_CST) > 0;
}

// The parked continuation whose slot was made first: the interpreter's table order. A wake that
// takes the chosen slot first makes the scan start again.
WeirFrame *weir_rt_slot_take_parked(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    for (;;) {
        int64_t best = -1, best_gen = 0, len = __atomic_load_n(&rt->len, __ATOMIC_ACQUIRE);
        for (int64_t i = 0; i < len; i++) {
            int64_t tag = slot_tag(slot_at(rt, i)), g = tag_gen(tag);
            if (tag_state(tag) == SLOT_PARKED && (best < 0 || g < best_gen)) {
                best = i;
                best_gen = g;
            }
        }
        if (best < 0) rt_halt("`slot_take_parked` with nothing parked");
        WeirSlot *s = slot_at(rt, best);
        if (!slot_cas(s, best_gen, SLOT_PARKED, SLOT_FREE)) continue;
        WeirFrame *k = s->cont;
        __atomic_sub_fetch(&rt->parked, 1, __ATOMIC_SEQ_CST);
        slot_free(rt, my_shard(rt), best);
        label_out(rt, k);
        return k;
    }
}

// Groups (R-Device clause 15). A group is a slot of its table in state SLOT_GROUP, made by
// `slot_group` as `slot_new` makes a key (a freed slot reused, else the array grown by a chunk
// through the backing) and named by the same (slot, generation) pair, so a group of another table
// matches nothing here; `slot_group_close` frees the slot. Its `group_live` counts the tasks
// `task_in` put in it that have not ended, `GROUP_ONE` each, and holds `GROUP_JOINED` while its
// join's continuation waits in `cont`. A task frame's header holds its group's slot index + 1 at
// byte `goff` (`mir::header_fields`; 0 for a plain task), which the lowering passes, and passes 0
// in a program with no group (lower/tasks.rs `Groups`), whose tasks have none; `body` is the
// frame of the `with` body, which has no task header. A park or submit copies the word into its
// slot (`weir_rt_slot_mark`), where the scans read it.
enum { GROUP_JOINED = 1, GROUP_ONE = 2 };

// Whether the run made a group: only then does `slot_drop` look for one left open (atomic).
static int groups_made = 0;

// Cancel walks in flight (`group_cancel_locked`), of any table (atomic): a `slot_group_close`
// that sees one waits for the runtime lock before it returns (`weir_rt_slot_group_close`).
static int64_t group_walks = 0;

// The group `g` names in `rt`'s table; one of another table halts, as would a closed one's, which
// no checked program names (`slot_group_close` consumes it).
static WeirSlot *group_at(WeirSlotsRt *rt, const WeirWaker *g) {
    int64_t i = slot_key(rt, g);
    WeirSlot *s = i >= 0 ? slot_at(rt, i) : NULL;
    if (!s || slot_state(s) != SLOT_GROUP) rt_halt("a group of another table");
    return s;
}

// The group word of continuation `k`'s task: 0 for the body's frame, a plain task, or any task of
// a program with no `task_in` (`goff` 0). Read only of a frame its reader owns or steps.
static int64_t group_word(const WeirFrame *k, const WeirFrame *body, int64_t goff) {
    if (!goff || k == body) return 0;
    return __atomic_load_n((const int64_t *)(const void *)((const char *)k + goff), __ATOMIC_RELAXED);
}

// In a program with groups, before a `slot_park` or `slot_submit` of `k` under key `w`:
// the slot keeps the group word of `k`'s task, stored while its parker still owns `k`, so the
// scans (`slot_group_cancel`, `joined_parked`) read the slot and never a frame that another
// thread's wake may free meanwhile (the review of decision 12910). The park's or submit's
// compare-and-swap publishes it; a stale key marks nothing, and the park then halts.
void weir_rt_slot_mark(WeirSlots *t, const WeirWaker *w, WeirFrame *k, WeirFrame *body, int64_t goff) {
    WeirSlotsRt *rt = rt_of(t);
    int64_t i = slot_key(rt, w);
    if (i >= 0) __atomic_store_n(&slot_at(rt, i)->group, (int32_t)group_word(k, body, goff), __ATOMIC_RELAXED);
}

// In a program with groups and some `shield`, before a suspending clause parks, readies or submits
// its continuation `k`: its task's group word says whether a `shield` covers the suspension.
void weir_rt_slot_shield(WeirFrame *k, WeirFrame *body, int64_t goff, uint8_t shielded) {
    int64_t gw = group_word(k, body, goff), to = shielded ? gw | GROUP_SHIELDED : gw & ~GROUP_SHIELDED;
    if (!gw || to == gw) return;
    __atomic_store_n((int64_t *)(void *)((char *)k + goff), to, __ATOMIC_RELAXED);
}

void weir_rt_slot_group(WeirSlots *t, WeirWaker *out) {
    __atomic_store_n(&groups_made, 1, __ATOMIC_RELAXED);
    slot_make(t, out, SLOT_GROUP);
}

// `task_in(g, f)`: the group counts one more task, one relaxed increment (the task's end, which
// decrements, is ordered after it by the task's hand-off to the table); the word its frame's header
// holds.
int64_t weir_rt_group_enter(WeirSlots *t, const WeirWaker *g) {
    WeirSlot *s = group_at(rt_of(t), g);
    __atomic_add_fetch(&s->group_live, GROUP_ONE, __ATOMIC_RELAXED);
    return g->slot + 1;
}

// A task of the group whose word is `gw` ended, by a return or by an unwind its `with` caught (a
// cancel's included): one decrement, with release. The end that empties a group whose join waits
// readies the join's continuation on this thread's shard; whoever takes it acquires that push, and
// the decrement acquired every earlier one, so the code after the join happens after every task's
// writes.
void weir_rt_group_leave(WeirSlots *t, int64_t gw) {
    WeirSlotsRt *rt = rt_of(t);
    WeirSlot *s = slot_at(rt, (gw & ~GROUP_SHIELDED) - 1);
    int64_t old = __atomic_load_n(&s->group_live, __ATOMIC_ACQUIRE);
    WeirFrame *k;
    do {
        // The last task of a joined group: the join's `cont`, published with `GROUP_JOINED`.
        k = old == GROUP_ONE + GROUP_JOINED ? s->cont : NULL;
    } while (!__atomic_compare_exchange_n(&s->group_live, &old, k ? 0 : old - GROUP_ONE, 0,
                                          __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE));
    if (!k) return;
    s->cont = NULL;
    ready_next(rt, k);
}

static void group_cancel_locked(WeirSlots *t, WeirSlotsRt *rt, int64_t gw0);

// `slot_group_join(self.s, &g, k)`: parks `k` until the group counts no task, or readies it now
// when it counts none; a `cancel` of it then halts (`SLOT_JOINED`). Under the runtime lock, so a
// second join finds the first's mark before it writes `cont`. The group's slot keeps the group
// word of the joiner's task (`group_word` of `k`, as `weir_rt_slot_mark` would store), which a
// cancel's walk reads to reach this group from the joiner's.
void weir_rt_slot_group_join(WeirSlots *t, const WeirWaker *g, WeirFrame *k, WeirFrame *body,
                             int64_t goff) {
    WeirSlotsRt *rt = rt_of(t);
    WeirSlot *s = group_at(rt, g);
    int64_t pw = group_word(k, body, goff) & ~GROUP_SHIELDED;
    label_in(rt, k);
    k->slot = SLOT_JOINED;
    rt_enter();
    int64_t old = __atomic_load_n(&s->group_live, __ATOMIC_ACQUIRE);
    if (old & GROUP_JOINED) rt_halt("a join of a group closed or joined");
    s->cont = k;
    __atomic_store_n(&s->group, (int32_t)pw, __ATOMIC_RELAXED);
    // A task of a cancelled group parks in this join (its group word names a live group: the task
    // counts in it): the group is cancelled too, as a cancel coming after the join would cancel
    // it. Decided before the join is published and counted as a walk then, so the group's last
    // task, which may end as soon as `GROUP_JOINED` is set, readies a join whose close sees the
    // walk (`weir_rt_slot_group_close`). A cancel of the joiner's group stored after this read
    // walks once this lock is left, and finds the join published.
    int walk = old >= GROUP_ONE && pw && !__atomic_load_n(&s->cancel, __ATOMIC_ACQUIRE) &&
               __atomic_load_n(&slot_at(rt, pw - 1)->cancel, __ATOMIC_ACQUIRE);
    if (walk) __atomic_add_fetch(&group_walks, 1, __ATOMIC_SEQ_CST);
    while (old >= GROUP_ONE) {
        if (__atomic_compare_exchange_n(&s->group_live, &old, old | GROUP_JOINED, 0, __ATOMIC_ACQ_REL,
                                        __ATOMIC_ACQUIRE)) {
            if (walk) {
                __atomic_store_n(&s->cancel, 1, __ATOMIC_RELEASE);
                group_cancel_locked(t, rt, g->slot + 1);
                return;
            }
            rt_leave();
            return;
        }
    }
    if (walk) __atomic_sub_fetch(&group_walks, 1, __ATOMIC_RELEASE);
    s->cont = NULL;
    rt_leave();
    ready_next(rt, k);
}

// `slot_group_close(self.s, g)`: the group's slot is freed, acquiring what its tasks' ends
// released; one that counts a task, or whose join waits, halts.
void weir_rt_slot_group_close(WeirSlots *t, const WeirWaker *g) {
    WeirSlotsRt *rt = rt_of(t);
    WeirSlot *s = group_at(rt, g);
    if (__atomic_load_n(&s->group_live, __ATOMIC_ACQUIRE) != 0) {
        rt_halt("`slot_group_close` of a group with a task not ended");
    }
    // A cancel's walk holds the runtime lock from its first slot read to its last, and a group
    // slot it saw, or queued by its word, must stay that group's until it ends, or a scope opened
    // on the reused slot would be readied or flagged by it. The slot goes to this thread's shard,
    // whose next `slot_make` on this thread alone reuses it (a surplus handed to the table moves
    // under the lock), then a fence and the count of walks in flight: a walk counts itself, then
    // fences, before its first read (`group_cancel_locked`, the join's), so either it reads the
    // slot freed, or this sees it counted and waits for the lock, which it holds to its end,
    // before the thread may reuse the slot.
    slot_free(rt, my_shard(rt), g->slot);
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    // Acquire, not relaxed: a value read after a walk's release decrement orders that walk's
    // reads before this thread's reuse of the slot in the language's model too, not only on
    // hardware that never makes a store visible ahead of the branch it depends on.
    if (__atomic_load_n(&group_walks, __ATOMIC_ACQUIRE)) {
        rt_enter();
        rt_leave();
    }
}

// `slot_group_cancelled(self.s)`: whether a cancel was requested of the group of `running`, the
// task of the table this thread steps innermost (null where none is: the body, `finally`, a
// suspending clause, whose task is its continuation).
uint8_t weir_rt_slot_group_cancelled(WeirSlots *t, WeirFrame *running, int64_t goff) {
    WeirSlotsRt *rt = rt_of(t);
    int64_t gw = running ? group_word(running, NULL, goff) & ~GROUP_SHIELDED : 0;
    return gw && __atomic_load_n(&slot_at(rt, gw - 1)->cancel, __ATOMIC_ACQUIRE);
}

// The parked slot made first whose continuation is a task of a group whose join waits, or -1, its
// generation in `*gen`: what the sweep cancels. The slot's group word is read between two reads of
// its tag, so it is the word of a continuation that stayed parked meanwhile.
static int64_t joined_parked(WeirSlotsRt *rt, int64_t *gen) {
    int64_t best = -1, len = __atomic_load_n(&rt->len, __ATOMIC_ACQUIRE);
    for (int64_t i = 0; i < len; i++) {
        WeirSlot *s = slot_at(rt, i);
        int64_t tag = slot_tag(s), g = tag_gen(tag);
        if (tag_state(tag) != SLOT_PARKED || (best >= 0 && g >= *gen)) continue;
        int64_t gw = __atomic_load_n(&s->group, __ATOMIC_RELAXED) & ~GROUP_SHIELDED;
        if (!gw || slot_tag(s) != tag) continue;
        if (!(__atomic_load_n(&slot_at(rt, gw - 1)->group_live, __ATOMIC_ACQUIRE) & GROUP_JOINED)) continue;
        best = i;
        *gen = g;
    }
    return best;
}

uint8_t weir_rt_slot_joined_parked(WeirSlots *t) {
    int64_t gen = 0;
    return joined_parked(rt_of(t), &gen) >= 0;
}

// `slot_take_joined_parked`, as `slot_take_parked` takes, of the slots `joined_parked` sees.
WeirFrame *weir_rt_slot_take_joined_parked(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    for (;;) {
        int64_t gen = 0, i = joined_parked(rt, &gen);
        if (i < 0) rt_halt("`slot_take_joined_parked` with no task of a joined group parked");
        WeirSlot *s = slot_at(rt, i);
        if (!slot_cas(s, gen, SLOT_PARKED, SLOT_FREE)) continue;
        WeirFrame *k = s->cont;
        __atomic_sub_fetch(&rt->parked, 1, __ATOMIC_SEQ_CST);
        slot_free(rt, my_shard(rt), i);
        label_out(rt, k);
        return k;
    }
}

// The table's release: its slot array's chunks, oldest first, then its state go back through its
// backing pair, once the runtime lock is left (the interpreter's `slot_drop`).
void weir_rt_slot_drop(WeirSlots *t) {
    if (dev_real) dev_batches_end();
    rt_enter();
    WeirSlotsRt *rt = rt_of(t);
    int holding = __atomic_load_n(&rt->parked, __ATOMIC_SEQ_CST) > 0 ||
                  __atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST) > 0;
    for (WeirShard *s = rt->shards; s; s = s->next) {
        holding |= shard_len(s) > 0 || __atomic_load_n(&s->hand, __ATOMIC_RELAXED) != NULL;
    }
    // A group's waiting join is a continuation the table holds; a group not closed halts after the
    // blocking calls, as the interpreter checks.
    int open = 0;
    for (int64_t i = 0; __atomic_load_n(&groups_made, __ATOMIC_RELAXED) && i < rt->len; i++) {
        WeirSlot *s = slot_at(rt, i);
        if (slot_state(s) != SLOT_GROUP) continue;
        open = 1;
        holding |= (__atomic_load_n(&s->group_live, __ATOMIC_ACQUIRE) & GROUP_JOINED) != 0;
    }
    if (holding) rt_halt("`slot_drop` of a table holding continuations");
    if (__atomic_load_n(&rt->blocking, __ATOMIC_SEQ_CST) > 0) {
        rt_halt("`slot_drop` of a table with a blocking call");
    }
    if (open) rt_halt("`slot_drop` of a table with a group not closed");
    if (rt->cancel_fd1) weir_dev_cancel_fd_close((int)rt->cancel_fd1 - 1);
    WeirSlotsRt **at = &live_tables;
    while (*at != rt) at = &(*at)->live_next;
    *at = rt->live_next;
    for (WeirShard *s = rt->shards, *n; s; s = n) {
        n = s->next;
        pthread_mutex_destroy(&s->lock);
        free(s->ring);
        free(s->timers);
        free(s);
    }
    for (int64_t j = 0; j < my_shards_len; j++) {
        if (my_shards[j].rt == rt) my_shards[j] = my_shards[--my_shards_len];
    }
    free(rt->labelled);
    free(rt->killed);
    __atomic_store_n(&t->rt, NULL, __ATOMIC_RELEASE);
    rt_leave();
    for (int c = 0; c < SLOT_CHUNKS && rt->chunk[c]; c++) {
        slots_backing(t, rt->chunk[c], (uint64_t)(c == 0 ? 8 : chunk_base(c)) * sizeof(WeirSlot));
    }
    slots_backing(t, rt, WEIR_SLOTS_STATE);
}
#endif

// What the scheduler and `sys_run` ask of the simulated device, under the runtime lock.
// Whether op `p` completes now, and its completion, by process `by`'s label (what it leaves
// unsynced is in that one's cache).
uint8_t weir_rt_sim_enabled(const WeirPending *p);
// When a simulated child completes `p`, one that waits for it, by itself; INT64_MAX for never.
int64_t weir_rt_sim_comes(const WeirPending *p);
void weir_rt_sim_complete(const WeirPending *p, int64_t by, WeirCompletion *out);
// The bytes byte op `p` would move now, or -1 (`device_full`).
int64_t weir_rt_sim_full(const WeirPending *p);
void weir_rt_sim_close(int64_t fd);
// The label of the socket op `p` of a peer reaches, or -1, and that of a socket just made.
int64_t weir_rt_sim_peer_label(const WeirPending *p);
void weir_rt_sim_label(int64_t fd, int64_t label);
// The device clock, the wall clock, the deadline of a timer of delay `d`, and a timer due at `due`.
int64_t weir_rt_sim_now(void);
int64_t weir_rt_sim_wall(void);
int64_t weir_rt_sim_deadline(int64_t d);
void weir_rt_sim_clock_to(int64_t due);
void weir_rt_sim_entropy(uint8_t *b, uint64_t n);
// The snapshot MAP descriptor `fd` holds, its length in `*len`; never null.
const uint8_t *weir_rt_sim_map(int64_t fd, uint64_t *len);

// A MAP descriptor of the simulated device carries this bit, so `weir_rt_map_bytes` on a real
// backend tells a `Loopback` one from the kernel's descriptor of the same number (no Weir code
// reads a descriptor's number).
#define SIM_MAP_TAG (INT64_C(1) << 40)

// The descriptor an op's first operand names: an `FdRef` is a pointer to the fd.
static int64_t pending_fd(const WeirPending *p) {
    return *(const int64_t *)p->a;
}

#if !defined(WEIR_RT_SIM)
// The simulated device (decision 389), all state under the runtime lock: descriptors `fd` 3, 4, …
// in creation order, as the interpreter's `Desc`s, in one table of listeners, connections, files
// and directories. A connection is one half of a loopback pair. A listener queues its server
// halves, up to its backlog, and `accept` pops the oldest. A file or directory descriptor names a
// node of the simulated file tree below. An op's access happens at its completion: its reap, or
// its `sys_run`.
enum { DESC_CLOSED, DESC_LISTENER, DESC_CONN, DESC_UDP, DESC_FILE, DESC_DIR, DESC_CHILD, DESC_PIPE, DESC_SEARCH, DESC_SIGNALS };

// A byte buffer: a connection's inbox (drained from the front) or a file's bytes.
typedef struct WeirBytes {
    uint8_t *p;
    size_t len, cap;
} WeirBytes;

// A datagram that reached a socket and nobody received yet.
typedef struct WeirDatagram {
    WeirDevAddr from;
    WeirBytes data;
} WeirDatagram;

typedef struct WeirDesc {
    int64_t kind;
    WeirDevAddr addr;      // a socket's own address
    int64_t backlog;       // the most server halves a listener queues
    int64_t *pend;         // a listener's queued server halves, oldest first
    int64_t npend, pendcap;
    int64_t peer;          // a connection's other half
    int peer_closed;       // a connection whose other half closed
    // A connection's shutdowns (systems.md §27.7, built to Linux's TCP): its own reading
    // (`shut_read`: a recv of an empty inbox answers 0, later bytes still arrive) and writing
    // (`shut_write`: a send is EPIPE), and its peer's writing (`peer_done`: end of file once the
    // inbox drains). Data reaching an end shut both ways resets the connection (`reset` on both
    // ends: no further send, shutdown or peer name), the receiver's next recv ECONNRESET (`err`).
    int shut_read, shut_write, peer_done, reset;
    int err;
    int dialed;            // a connection's end CONNECT made: it holds its port against a LISTEN
    int stopped;           // a listener a read shutdown stopped: it takes no connection
    int shares;            // a listener or UDP socket made with WEIR_DEV_SHARE_PORT
    int64_t reached;       // how many connections or datagrams reached it
    WeirDatagram *grams;   // a UDP socket's datagrams, oldest first
    int64_t ngrams, gramcap;
    int64_t nheld;         // of them the last, held back: the next that comes goes before them
    int64_t options[6];    // a socket's options by their numbers, kept and answered with no effect
    WeirBytes data;        // a connection's inbox
    int64_t node;          // a file's or directory's node of the simulated tree
    uint32_t signals, came; // a signal descriptor's set, and those sent and not read, a bit each
    int read, write;       // the access a file was opened for
    int append;            // each write through it goes at the file's end
    int unsynced;          // its close brings nothing to the device (OPENAT's UNSYNCED)
    int64_t lock;          // its lock of its file, WEIR_DEV_LOCK_*
    int dirty;             // a write through it completed since its last sync (decision 4508)
    int failed;            // owes a failed sync's error its next sync reports (errseq's f_wb_err)
    // A socket's label: the label of the `Loopback` completion that made it (R-Device clause 14),
    // -1 when none did; a server half takes its listener's until an accept hands it out.
    int64_t label;
    WeirBytes snap;        // a MAP open's snapshot of its file (R-Path clause 6)
    int64_t proc;          // a child's, and its pipe's: its process
    int stream;            // a child's pipe: which of its streams
    int64_t before, after; // the open descriptors made last before it and first after it, or -1
} WeirDesc;

static WeirDesc *descs = NULL;
static int64_t ndescs = 0, descs_cap = 0;
// The open descriptors in the order they were made: a run that opens and closes many looks at
// those it holds, not at every one it had.
static int64_t desc_first = -1, desc_last = -1;

// The simulated device's clock (the interpreter's `device_clock`), under the runtime lock: the
// latest deadline of the timers completed so far, so it never goes back and two runs that complete
// the same timers read the same times.
static int64_t sim_clock = 0;

// The deadline of a timer of delay `d` started now (the interpreter's `deadline`): the clock plus
// `d`, none for a non-positive one, saturating. Under the runtime lock.
int64_t weir_rt_sim_deadline(int64_t d) {
    int64_t t;
    return __builtin_add_overflow(sim_clock, d > 0 ? d : 0, &t) ? INT64_MAX : t;
}

// A timer that completes moves the clock to its deadline `due` unless it is past it already (the
// interpreter's `clock_to`). Under the runtime lock.
void weir_rt_sim_clock_to(int64_t due) {
    if (due > sim_clock) sim_clock = due;
}

int64_t weir_rt_sim_now(void) { return sim_clock; }

// The simulated wall clock (the interpreter's `wall_clock`, systems.md §27.5): the epoch plus the
// device clock, saturating, so it moves only by completed timeouts. Under the runtime lock.
int64_t weir_rt_sim_wall(void) {
    int64_t t;
    return __builtin_add_overflow(WEIR_DEV_SIM_WALL_EPOCH_NS, sim_clock, &t) ? INT64_MAX : t;
}

// The simulated device's entropy stream position (the interpreter's `device_entropy`), under the
// runtime lock: the bytes GETRANDOM drew so far, so a run draws `weir_dev_sim_entropy`'s stream
// from its start, as each interpreted run and path does.
static uint64_t sim_entropy_at = 0;

void weir_rt_sim_entropy(uint8_t *b, uint64_t n) {
    weir_dev_sim_entropy(sim_entropy_at, b, n);
    sim_entropy_at += n;
}

// The bytes a socket's buffers are said to have until an option says otherwise.
#define SIM_BUFFER 65536

static int64_t desc_new(int64_t kind) {
    if (ndescs == descs_cap) {
        descs_cap = descs_cap ? descs_cap * 2 : 8;
        descs = (WeirDesc *)raw_grow(descs, (size_t)descs_cap, sizeof(WeirDesc));
    }
    descs[ndescs] = (WeirDesc){.kind = kind, .label = -1, .before = desc_last, .after = -1};
    descs[ndescs].options[WEIR_DEV_OPTION_RECV_BUFFER] = SIM_BUFFER;
    descs[ndescs].options[WEIR_DEV_OPTION_SEND_BUFFER] = SIM_BUFFER;
    if (desc_last < 0) desc_first = ndescs;
    else descs[desc_last].after = ndescs;
    desc_last = ndescs;
    return 3 + ndescs++;
}

// Descriptor `d` closes: it leaves the open ones.
static void desc_drop(WeirDesc *d) {
    d->kind = DESC_CLOSED;
    if (d->before < 0) desc_first = d->after;
    else descs[d->before].after = d->after;
    if (d->after < 0) desc_last = d->before;
    else descs[d->after].before = d->before;
}

void weir_rt_sim_label(int64_t fd, int64_t label) { descs[fd - 3].label = label; }

// The open descriptor `fd` names, or null for a closed or unknown one.
static WeirDesc *desc_open(int64_t fd) {
    int64_t i = (fd & ~SIM_MAP_TAG) - 3;
    if (i < 0 || i >= ndescs || descs[i].kind == DESC_CLOSED) return NULL;
    return &descs[i];
}

// The open descriptor `fd` names; a closed or unknown one is ill, as in the interpreter.
static WeirDesc *desc_of(int64_t fd) {
    WeirDesc *d = desc_open(fd);
    if (!d) rt_halt("a device op names no open descriptor");
    return d;
}
#endif

// The real backend's op for `p` (decision 390): an `FdRef` operand names its descriptor through
// a pointer, a consumed `Fd` (CLOSE) in `x`; paths and buffers pass as they are, the
// backend copying a path it must keep (rt_dev.c's file pool).
#if !defined(WEIR_RT_SCHED)
static WeirDevOp dev_op_of(const WeirPending *p) {
    WeirDevOp op = {p->op, -1, p->b, (uint64_t)p->len, p->x, p->y, p->b2, (uint64_t)p->len2};
    switch (p->op) {
    case WEIR_DEV_RECV:
    case WEIR_DEV_SEND:
    case WEIR_DEV_READ_AT:
    case WEIR_DEV_WRITE_AT:
    case WEIR_DEV_ACCEPT:
    case WEIR_DEV_POLL:
    case WEIR_DEV_OPENAT:
    case WEIR_DEV_MKDIRAT:
    case WEIR_DEV_REMOVEAT:
    case WEIR_DEV_RENAMEAT:
    case WEIR_DEV_SIZE:
    case WEIR_DEV_LIST:
    case WEIR_DEV_SYNC:
    case WEIR_DEV_STATAT:
    case WEIR_DEV_FSTAT:
    case WEIR_DEV_READLINKAT:
    case WEIR_DEV_SYMLINKAT:
    case WEIR_DEV_SHUTDOWN:
    case WEIR_DEV_SOCKNAME:
    case WEIR_DEV_LINKAT:
    case WEIR_DEV_SET_SIZE:
    case WEIR_DEV_LOCK:
    case WEIR_DEV_SEND_TO:
    case WEIR_DEV_RECV_FROM:
    case WEIR_DEV_SET_OPTION:
    case WEIR_DEV_GET_OPTION:
    case WEIR_DEV_CHILD_PIPE:
    case WEIR_DEV_KILL:
    case WEIR_DEV_FIND_PROGRAM:
        op.fd = pending_fd(p);
        break;
    case WEIR_DEV_SPAWN:
        // The directory, its second descriptor, came where a first buffer does.
        op = (WeirDevOp){p->op, pending_fd(p), p->b2, (uint64_t)p->len2, *(const int64_t *)p->b, 0, NULL, 0};
        break;
    case WEIR_DEV_CLOSE:
        op.fd = p->x;
        op.y = fd_sync_take(p->x); // sync first (decision 4508)
        break;
    }
    return op;
}

// Submits `p` on this thread's worker under `key`.
static void dev_submit_op(const WeirPending *p, int64_t key) {
    WeirDevOp op = dev_op_of(p);
    weir_dev_submit(dev_w, (uint64_t)key, &op);
}

// Runs `p` as a blocking call (`weir_dev_run`) on a thread without a worker, the lock released
// as `dev_pump` releases it for its kernel wait. 1 on success; `*val` is the result or errno.
static int64_t dev_run_unlocked(const WeirPending *p, int64_t *val) {
    WeirDevOp op = dev_op_of(p);
    out_flush_locked();
    pthread_mutex_unlock(&rt_lock);
    int64_t ok = weir_dev_run(&op, val);
    pthread_mutex_lock(&rt_lock);
    return ok;
}

// Decision 576: in-flight entry `i` of `t`, submitted by a thread that could not attach a worker
// (`dev_me` gave `err`). LISTEN, BIND, CLOSE, SHUTDOWN, SOCKNAME and the options act inside a worker's
// submit too and
// a file op is a blocking call on the file pool (decision 4134), so each runs here as a blocking
// call with its own result. A timer, a sleep's or a timed park's, does not run here: a cancel or a
// wake may end it first, by a task this thread may be the one to run, so it is listed with its
// deadline on the monotonic clock in `pend.y` (its operands leave `y` unused) and completes once
// woken, cancelled or due (`unattached_completes`, `unattached_apply`); every thread bounds its
// waits, kernel waits included, by that deadline (`park_due`, decisions 11702, 11706, 16224). Any
// other op waits on a descriptor, and blocking on it could wait for this thread's own tasks, so it
// fails with `err`. An entry that is no timer has its result and is applied at once: a reaper may
// never look, its executor's threads all waiting in `slot_next`.
static void dev_submit_unattached(WeirSlotsRt *rt, int64_t i, const WeirPending *p, int err) {
    int64_t ok = 0, val = err;
    WeirSlot *s = slot_at(rt, i);
    if (dev_timer(p->op)) {
        int64_t now = weir_dev_now(), d = p->x > 0 ? p->x : 0;
        s->pend.y = d > INT64_MAX - now ? INT64_MAX : now + d;
        s->next_free = 0;
        if (rt->inflight_tail) slot_at(rt, rt->inflight_tail - 1)->next_free = i + 1;
        else __atomic_store_n(&rt->inflight_head, i + 1, __ATOMIC_RELAXED);
        rt->inflight_tail = i + 1;
        __atomic_add_fetch(&unattached_timers, 1, __ATOMIC_SEQ_CST);
        // Each thread already waiting goes round to bound its wait by the new deadline.
        for (WeirWaiter *w = waiters; w; w = w->next) {
            if (w != my_waiter) waiter_wake(w);
        }
        next_notify(rt, NULL, NULL, CHOICE_QUIET); // and one napping in `slot_reap` (`reap_nap`)
        return;
    }
    if (p->op == WEIR_DEV_LISTEN || p->op == WEIR_DEV_BIND || p->op == WEIR_DEV_CLOSE ||
        p->op == WEIR_DEV_SHUTDOWN || p->op == WEIR_DEV_SOCKNAME || p->op == WEIR_DEV_SET_OPTION ||
        p->op == WEIR_DEV_GET_OPTION || weir_dev_file_op(p->op)) {
        ok = dev_run_unlocked(p, &val);
    }
    slot_ready(rt, i, slot_finish(rt, i, ok, val));
    rt_wake();
}
#endif

#if !defined(WEIR_RT_SIM)
// The simulated host has no address but loopback's, 127.0.0.0/8 and ::1; 0.0.0.0 is every IPv4
// address of it to a listener and the host itself to a connect, and :: the same of IPv6, as on Linux
// (the interpreter's `SockAddr`).
static int addr_loopback(const WeirDevAddr *a) {
    WeirDevAddr l = weir_dev_addr_loopback(a->family, a->port);
    return a->family == WEIR_DEV_ADDR_IPV4 ? a->ip[0] == 127 : memcmp(a->ip, l.ip, sizeof l.ip) == 0;
}

// Whether the two are one address, their ports aside.
static int addr_same(const WeirDevAddr *a, const WeirDevAddr *b) {
    return a->family == b->family && a->scope == b->scope && memcmp(a->ip, b->ip, sizeof a->ip) == 0;
}

// Where what is sent to `to` arrives: the host itself for 0.0.0.0 or ::.
static WeirDevAddr addr_reached(WeirDevAddr to) {
    return weir_dev_addr_any(&to) ? weir_dev_addr_loopback(to.family, to.port) : to;
}

// Whether two sockets bound to `a` and `b` would share an address: one port of one family, on the
// same IP or with either on every one.
static int addr_overlaps(const WeirDevAddr *a, const WeirDevAddr *b) {
    return a->port == b->port && a->family == b->family &&
           (addr_same(a, b) || weir_dev_addr_any(a) || weir_dev_addr_any(b));
}

// How well socket `d`, bound, serves what is sent to `to`: 2 on that address, 1 on every address of
// the host, which `to` is one of, 0 not.
static int addr_serves(const WeirDesc *d, const WeirDevAddr *to) {
    if (d->addr.port != to->port || d->addr.family != to->family) return 0;
    if (addr_same(&d->addr, to)) return 2;
    return weir_dev_addr_any(&d->addr) && addr_loopback(to);
}

// The open socket of `kind`, DESC_LISTENER or DESC_UDP, that a connect or a datagram to `to`
// (`addr_reached`) reaches, as its fd, 0 when none. Of those that serve it best and no read shutdown
// stopped, more than one where they share the port (WEIR_DEV_SHARE_PORT), it is the one the fewest
// reached, the oldest of equals; the kernel spreads what comes over them by a hash.
static int64_t socket_serving(const WeirDevAddr *to, int64_t kind) {
    int64_t at = -1;
    int best = 0;
    for (int64_t i = desc_first; i >= 0; i = descs[i].after) {
        if (descs[i].kind != kind || descs[i].stopped) continue;
        int s = addr_serves(&descs[i], to);
        if (s > best || (s && s == best && descs[i].reached < descs[at].reached)) {
            at = i;
            best = s;
        }
    }
    return at < 0 ? 0 : 3 + at;
}

// Whether a socket holds an address a listen on `addr` would share (EADDRINUSE): a listener a read
// shutdown has not stopped, unless both share their port (`shares`), or a connect's own end
// (`dialed`), which binds without SO_REUSEADDR (rt_dev.c `conn_socket`; an accepted end shares its
// listener's, as Linux's bind lets the listener's SO_REUSEADDR). The interpreter's
// `Listener::overlaps` and `Conn::holds`.
static int listener_beside(const WeirDevAddr *addr, int shares) {
    for (int64_t i = desc_first; i >= 0; i = descs[i].after) {
        int holds = descs[i].kind == DESC_LISTENER && !descs[i].stopped && !(shares && descs[i].shares);
        holds |= descs[i].kind == DESC_CONN && descs[i].dialed;
        if (holds && addr_overlaps(&descs[i].addr, addr)) return 1;
    }
    return 0;
}

// The same for a UDP socket on `addr`, whose ports are no listener's.
static int udp_beside(const WeirDevAddr *addr, int shares) {
    for (int64_t i = desc_first; i >= 0; i = descs[i].after) {
        if (descs[i].kind != DESC_UDP || (shares && descs[i].shares)) continue;
        if (addr_overlaps(&descs[i].addr, addr)) return 1;
    }
    return 0;
}

// The lowest port from 32768 no listener and no connection holds, or with `udp` no UDP socket (the
// interpreter's `free_port`, systems.md §27.7): what a LISTEN or BIND on port 0 binds and a
// CONNECT's own end takes. 0 when every one is taken.
static uint16_t sim_free_port(int udp) {
    for (uint32_t port = 32768; port <= 65535; port++) {
        int used = 0;
        for (int64_t i = desc_first; i >= 0 && !used; i = descs[i].after)
            used = (udp ? descs[i].kind == DESC_UDP
                        : descs[i].kind == DESC_LISTENER || descs[i].kind == DESC_CONN) &&
                   descs[i].addr.port == port;
        if (!used) return (uint16_t)port;
    }
    return 0;
}

// `b` grown to `len` bytes, zero-filled past its old end.
static void bytes_grow(WeirBytes *b, size_t len) {
    if (len <= b->len) return;
    if (len > b->cap) {
        size_t cap = b->cap ? b->cap : 8;
        while (cap < len) cap *= 2;
        b->p = (uint8_t *)raw_grow(b->p, cap, 1);
        b->cap = cap;
    }
    memset(b->p + b->len, 0, len - b->len);
    b->len = len;
}

static void bytes_append(WeirBytes *b, const uint8_t *src, size_t n) {
    if (n == 0) return;
    size_t at = b->len;
    bytes_grow(b, at + n);
    memcpy(b->p + at, src, n);
}

// Drops the first `n` bytes of `b`.
static void bytes_drop(WeirBytes *b, size_t n) {
    if (n == 0) return;
    memmove(b->p, b->p + n, b->len - n);
    b->len -= n;
}

// Gives `b`'s bytes back.
static void bytes_free(WeirBytes *b) {
    free(b->p);
    *b = (WeirBytes){0};
}

// A listener queues server half `fd`, or pops its oldest one.
static void backlog_push(WeirDesc *l, int64_t fd) {
    if (l->npend == l->pendcap) {
        l->pendcap = l->pendcap ? l->pendcap * 2 : 4;
        l->pend = (int64_t *)raw_grow(l->pend, (size_t)l->pendcap, sizeof(int64_t));
    }
    l->pend[l->npend++] = fd;
}

static int64_t backlog_pop(WeirDesc *l) {
    int64_t fd = l->pend[0];
    l->npend--;
    memmove(l->pend, l->pend + 1, (size_t)l->npend * sizeof(int64_t));
    return fd;
}

// The simulated file tree (R-Path; the interpreter's `FsNode`s, src/interp/files.rs, its oracle):
// node 0 is the root directory `op_cwd` opens, empty at the run's start. A directory's entries
// are sorted bytewise; a node stays while descriptors name it after its last entry goes (`links` 0),
// and a file's bytes are given back once it is neither linked nor open. Harness memory
// (`raw_grow`), as the descriptors are; nodes are named by index, since the table moves.
typedef struct SimEntry {
    uint8_t *name;
    size_t len;
    int64_t node;
} SimEntry;

// A write no sync has made durable (the interpreter's `Unsynced`, systems.md §21.14): where it
// landed and its length, the file's length before it, and the bytes it overwrote below that
// length (none for an append), so a crash can take it back. `to`: -1, or the length SET_SIZE made
// it, a change of `len` 0 with `off` the shorter length and `old` the bytes it cut. `doomed`: a failed sync left it
// readable but not durable; no later sync makes it durable and every crash takes it back. `by`:
// the label of the process whose op made it (`fs_by`).
typedef struct SimWrite {
    int64_t off, len, before;
    int64_t to;
    uint8_t *old;
    int64_t nold;
    int doomed;
    int64_t by;
} SimWrite;

// A node's kind, its mode's type bits (`st_mode >> 12`, `syntax::FileKind`): what a listing's
// kind byte and its record's mode say.
typedef enum { SIM_DIR = 4, SIM_FILE = 8, SIM_LINK = 10 } SimKind;
// A simulated socket's mode in its record (`FSTAT`): `FileKind::Socket` and every permission.
#define SIM_SOCKET_MODE 0140777u

typedef struct SimNode {
    SimKind kind;
    uint32_t mode;  // its permissions, as whoever made it asked for them
    int64_t links;  // how many entries of directories name it
    int64_t opens;  // a file's open descriptors
    int64_t parent; // a directory's parent (the root's is itself)
    WeirBytes data; // a file's bytes, a link's target
    SimEntry *ents; // a directory's entries, sorted by name
    int64_t nents, ents_cap;
    SimWrite *unsynced; // a file's writes no sync has made durable, oldest first
    int64_t nunsynced, unsynced_cap;
    int listed;     // in `fs_listed`
    // A failed sync's error no description has reported: a descriptor opened meanwhile owes it
    // too (`WeirDesc.failed`, errseq), until a sync reports it or a crash settles the node.
    int failed;
    // Its record's inode number and its birth, status change and modification times on the wall
    // clock (the interpreter's `files::meta::Meta`, systems.md §27.3).
    int64_t ino, born, changed, modified;
} SimNode;

static SimNode *fs_nodes = NULL;
static int64_t fs_nnodes = 0, fs_cap = 0;
// Every file holding an unsynced write, and maybe some that did: `fs_file_of` drops those, so that
// it looks at no other file the run made.
static int64_t *fs_listed = NULL;
static int64_t fs_nlisted = 0, fs_listed_cap = 0;
// The next node's inode number (the interpreter's `M::inodes`, decision 11503): the root has 1.
static int64_t fs_inodes = 1;
// The walk's stack of the directories a path went down through, and the components still to
// take, the next one last (`sim_resolve`).
static int64_t *walk_stack = NULL;
static int64_t walk_cap = 0;
typedef struct SimPart {
    const uint8_t *p;
    size_t n;
} SimPart;
static SimPart *walk_todo = NULL;
static int64_t todo_cap = 0;
// The label (R-Device clause 14) of the process whose device op runs now: its continuation's for
// an entry `inflight_complete` completes, else 0 (the interpreter's `op_by`). Under `rt_lock`.
static int64_t fs_by = 0;

// A node of permissions `mode` the run makes now, with one name: the next inode number, all its times the wall clock's now.
static int64_t fs_node_new(SimKind kind, int64_t parent, uint32_t mode) {
    if (fs_nnodes == fs_cap) {
        fs_cap = fs_cap ? fs_cap * 2 : 8;
        fs_nodes = (SimNode *)raw_grow(fs_nodes, (size_t)fs_cap, sizeof(SimNode));
    }
    int64_t now = weir_rt_sim_wall();
    fs_nodes[fs_nnodes] = (SimNode){.kind = kind, .mode = mode, .links = 1, .parent = parent,
                                    .ino = fs_inodes++, .born = now, .changed = now, .modified = now};
    return fs_nnodes++;
}

// Node `n`'s contents changed now: a file's bytes, a directory's names (the interpreter's
// `stamp`).
static void fs_stamp(int64_t n) {
    fs_nodes[n].modified = fs_nodes[n].changed = weir_rt_sim_wall();
}

// File `x`'s write records are dropped: a truncation, a reclaim, or a crash that settled them.
static void fs_forget(SimNode *x) {
    for (int64_t i = 0; i < x->nunsynced; i++) free(x->unsynced[i].old);
    x->nunsynced = 0;
}

static void fs_push_write(SimNode *x, SimWrite w) {
    if (!x->listed) {
        if (fs_nlisted == fs_listed_cap) {
            fs_listed_cap = fs_listed_cap ? fs_listed_cap * 2 : 4;
            fs_listed = (int64_t *)raw_grow(fs_listed, (size_t)fs_listed_cap, sizeof(int64_t));
        }
        fs_listed[fs_nlisted++] = x - fs_nodes;
        x->listed = 1;
    }
    if (x->nunsynced == x->unsynced_cap) {
        x->unsynced_cap = x->unsynced_cap ? x->unsynced_cap * 2 : 4;
        x->unsynced = (SimWrite *)raw_grow(x->unsynced, (size_t)x->unsynced_cap, sizeof(SimWrite));
    }
    x->unsynced[x->nunsynced++] = w;
}

// Records a write of `len` bytes at `off` to file `x`, about to land, for a crash to take back.
static void fs_record(SimNode *x, uint64_t off, int64_t len) {
    size_t have = x->data.len, lo = off < have ? (size_t)off : have;
    size_t hi = off + (uint64_t)len < have ? (size_t)(off + (uint64_t)len) : have;
    uint8_t *old = NULL;
    if (hi > lo) {
        old = (uint8_t *)raw_grow(NULL, hi - lo, 1);
        memcpy(old, x->data.p + lo, hi - lo);
    }
    fs_push_write(x, (SimWrite){(int64_t)off, len, (int64_t)have, -1, old, (int64_t)(hi - lo), 0,
                                fs_by});
}

// Makes `b` `len` bytes long, zeros past its old end.
static void bytes_resize(WeirBytes *b, size_t len) {
    bytes_grow(b, len);
    b->len = len;
}

// Takes write `w`, which no later write still changes, back from bytes `b`: the bytes it
// overwrote or cut return and `b` has its length before it.
static void bytes_put(WeirBytes *b, int64_t off, const uint8_t *d, int64_t n);
static void fs_undo(WeirBytes *b, const SimWrite *w) {
    bytes_put(b, w->off, w->old, w->nold);
    if (b->len > (size_t)w->before) b->len = (size_t)w->before;
}

// `n` bytes of `d` written into `b` at `off`, growing it with zeros as a write past the end does.
static void bytes_put(WeirBytes *b, int64_t off, const uint8_t *d, int64_t n) {
    if (n <= 0) return;
    bytes_grow(b, (size_t)(off + n));
    memcpy(b->p + off, d, (size_t)n);
}

// The outcomes `fs_settle_file` numbers past those of `disk_settle` (the interpreter's
// `Settle::Lengths` and `Settle::Hole`).
enum { SIM_LENGTHS = 5, SIM_HOLE = 6 };

// Whether a crash with outcome `how` leaves write `w`, the `last` not doomed or not, and the `first`
// write of bytes that is not or not, whole.
static int fs_whole(const SimWrite *w, int first, int last, int64_t how) {
    if (w->doomed || how <= 0) return 0;
    if (how == SIM_HOLE) return !first;
    return how == SIM_LENGTHS ? w->to >= 0 : how == 1 || !last;
}

// The interpreter's `settle_writes`: writes `ws[0..n)`, oldest first, of a file now holding `b`,
// left as a crash with outcome `how` leaves them (0 or less all lost; 1 kept; else the last one
// not doomed torn, 2 to its first half, the file no longer than it reaches, 3 to its second half,
// 4 or more to its first half with the file as long as if it were written whole), a doomed one
// always taken back. A write older than every write not kept whole stays as it is; the others are
// taken back newest first and those kept put back, oldest first, as each was when written. With
// SIM_LENGTHS each change of length is kept and each write lost, the length having gone to the
// journal and the data nowhere; with SIM_HOLE the oldest write is lost and every later change kept,
// the disk having written them in another order.
static void fs_settle_writes(WeirBytes *b, const SimWrite *ws, int64_t n, int64_t how) {
    int64_t last = -1;
    for (int64_t i = n; i-- > 0;) {
        if (!ws[i].doomed) {
            last = i;
            break;
        }
    }
    int64_t first = 0;
    while (first < n && (ws[first].doomed || ws[first].to >= 0)) first++;
    int64_t from = 0;
    while (from < n && fs_whole(&ws[from], from == first, from == last, how)) from++;
    if (from == n) return;
    uint8_t **data = (uint8_t **)raw_grow(NULL, (size_t)(n - from), sizeof(uint8_t *));
    for (int64_t i = n; i-- > from;) {
        const SimWrite *w = &ws[i];
        uint8_t *d = NULL;
        int torn = i == last && how >= 2 && how < SIM_LENGTHS;
        if (torn || fs_whole(w, i == first, i == last, how)) {
            d = (uint8_t *)raw_grow(NULL, w->len ? (size_t)w->len : 1, 1);
            if (w->len) memcpy(d, b->p + w->off, (size_t)w->len);
        }
        data[i - from] = d;
        fs_undo(b, w);
    }
    for (int64_t i = from; i < n; i++) {
        uint8_t *d = data[i - from];
        if (!d) continue;
        const SimWrite *w = &ws[i];
        int64_t h = w->len / 2;
        if (w->to >= 0) {
            // A length does not tear: torn, it is lost.
            if (fs_whole(w, i == first, i == last, how)) bytes_resize(b, (size_t)w->to);
        } else if (i == last && how >= 2 && how < SIM_LENGTHS) {
            if (how >= 3) bytes_grow(b, (size_t)(w->off + w->len));
            if (how == 3) bytes_put(b, w->off + h, d + h, w->len - h);
            else bytes_put(b, w->off, d, h);
        } else {
            bytes_put(b, w->off, d, w->len);
        }
        free(d);
    }
    free(data);
}

// A sync of file `x` that answers Ok (the interpreter's `synced`): its unsynced writes are
// durable, but for those a failed sync doomed, which stay unsynced as one doomed write taking the
// file back to what the disk holds, by the oldest one's process.
static void fs_synced(SimNode *x) {
    int doomed = 0;
    int64_t by = 0;
    for (int64_t i = x->nunsynced; i-- > 0;) {
        if (!x->unsynced[i].doomed) continue;
        doomed = 1;
        by = x->unsynced[i].by;
    }
    if (!doomed) {
        fs_forget(x);
        return;
    }
    WeirBytes disk = {0};
    bytes_put(&disk, 0, x->data.p, (int64_t)x->data.len);
    fs_settle_writes(&disk, x->unsynced, x->nunsynced, 1);
    fs_forget(x);
    size_t off = 0;
    while (off < disk.len && off < x->data.len && disk.p[off] == x->data.p[off]) off++;
    if (off < x->data.len || off < disk.len) {
        size_t nold = disk.len - off;
        uint8_t *old = NULL;
        if (nold > 0) {
            old = (uint8_t *)raw_grow(NULL, nold, 1);
            memcpy(old, disk.p + off, nold);
        }
        fs_push_write(x, (SimWrite){(int64_t)off, (int64_t)(x->data.len - off), (int64_t)disk.len,
                                    -1, old, (int64_t)nold, 1, by});
    }
    bytes_free(&disk);
}

// The root directory, made at the first file op as the interpreter's is at the run's start:
// inode 1, its times the wall clock's epoch.
static int64_t fs_root(void) {
    if (fs_nnodes == 0) {
        fs_node_new(SIM_DIR, 0, 0755);
        SimNode *r = &fs_nodes[0];
        r->born = r->changed = r->modified = WEIR_DEV_SIM_WALL_EPOCH_NS;
    }
    return 0;
}

// `a` against `b` bytewise, a prefix first: the order of the interpreter's `BTreeMap<Vec<u8>, _>`.
static int name_cmp(const uint8_t *a, size_t na, const uint8_t *b, size_t nb) {
    int c = na && nb ? memcmp(a, b, na < nb ? na : nb) : 0;
    if (c) return c;
    return (na > nb) - (na < nb);
}

// Where `name` is among directory `d`'s entries, or where it would go (`*found` 0).
static int64_t fs_find(int64_t d, const uint8_t *name, size_t n, int *found) {
    const SimNode *dn = &fs_nodes[d];
    int64_t lo = 0, hi = dn->nents;
    while (lo < hi) {
        int64_t mid = lo + (hi - lo) / 2;
        int c = name_cmp(dn->ents[mid].name, dn->ents[mid].len, name, n);
        if (c == 0) {
            *found = 1;
            return mid;
        }
        if (c < 0) lo = mid + 1;
        else hi = mid;
    }
    *found = 0;
    return lo;
}

// The node directory `d` names `name`, or -1.
static int64_t fs_lookup(int64_t d, const uint8_t *name, size_t n) {
    int found;
    int64_t at = fs_find(d, name, n, &found);
    return found ? fs_nodes[d].ents[at].node : -1;
}

// Enters `node` in directory `d` as `name`, which it does not hold.
static void fs_insert(int64_t d, const uint8_t *name, size_t n, int64_t node) {
    int found;
    int64_t at = fs_find(d, name, n, &found);
    SimNode *dn = &fs_nodes[d];
    if (dn->nents == dn->ents_cap) {
        dn->ents_cap = dn->ents_cap ? dn->ents_cap * 2 : 4;
        dn->ents = (SimEntry *)raw_grow(dn->ents, (size_t)dn->ents_cap, sizeof(SimEntry));
    }
    memmove(dn->ents + at + 1, dn->ents + at, (size_t)(dn->nents - at) * sizeof(SimEntry));
    uint8_t *copy = (uint8_t *)raw_grow(NULL, n, 1);
    memcpy(copy, name, n);
    dn->ents[at] = (SimEntry){copy, n, node};
    dn->nents++;
}

// Takes entry `name` out of directory `d`; its node, or -1 when there is none.
static int64_t fs_remove_entry(int64_t d, const uint8_t *name, size_t n) {
    int found;
    int64_t at = fs_find(d, name, n, &found);
    if (!found) return -1;
    SimNode *dn = &fs_nodes[d];
    int64_t node = dn->ents[at].node;
    free(dn->ents[at].name);
    dn->nents--;
    memmove(dn->ents + at, dn->ents + at + 1, (size_t)(dn->nents - at) * sizeof(SimEntry));
    return node;
}

// A name change no sync of a directory has made durable (the interpreter's `NameChange`,
// systems.md §21.14): each entry it changed, as its directory, name and the node it held before
// (-1: no entry), and each directory it moved (`moved`, -1: none) with its parent before: two at
// most, where a rename swapped two names.
typedef struct SimEdit {
    int64_t dir;
    uint8_t *name;
    size_t len;
    int64_t old;
    int swaps; // a rename's second edit: what it held goes where the first's was
} SimEdit;

// `doomed`: a failed sync of a directory it changed left it, and no later change stands on it
// (one would revive it, `fs_note`); no sync makes it durable and every crash
// takes it back. `by`: the label of the process whose op made it (`fs_by`).
typedef struct SimNames {
    SimEdit e[2];
    int nedits;
    int64_t moved[2], was[2];
    int64_t *over; // the directories the moved ones went beneath, up to the root
    int64_t nover;
    int64_t gone; // the directory it removed or put another in the place of, once empty, or -1
    int doomed;
    int64_t by;
} SimNames;

// The tree's unsynced name changes, oldest first.
static SimNames *fs_names = NULL;
static int64_t fs_nnames = 0, fs_names_cap = 0;

// Whether change `c` changed an entry of directory `d`.
static int fs_names_changed(const SimNames *c, int64_t d) {
    return c->e[0].dir == d || (c->nedits == 2 && c->e[1].dir == d);
}

// Whether change `c` stands on `on`, made before it (the interpreter's `stands_on`): they changed
// entries of one directory, or `c` removed a directory `on` changed an entry of, which would not be
// empty were `on` alone taken back, or moved a directory beneath one `on` moved, which would be
// beneath itself.
static int fs_names_stand(const SimNames *c, const SimNames *on) {
    for (int j = 0; j < c->nedits; j++)
        if (fs_names_changed(on, c->e[j].dir)) return 1;
    if (c->gone >= 0 && fs_names_changed(on, c->gone)) return 1;
    for (int64_t i = 0; i < c->nover; i++)
        if (c->over[i] == on->moved[0] || c->over[i] == on->moved[1]) return 1;
    return 0;
}

// The interpreter's `spread`: marks each change (each doomed one alone, `doomed`) that stands on a
// marked one or under one, and so on from it; how many more.
static int64_t fs_names_spread(uint8_t *mark, int doomed) {
    int64_t *todo = (int64_t *)raw_grow(NULL, (size_t)fs_nnames, sizeof(int64_t));
    int64_t ntodo = 0, more = 0;
    for (int64_t i = 0; i < fs_nnames; i++)
        if (mark[i]) todo[ntodo++] = i;
    while (ntodo > 0) {
        int64_t i = todo[--ntodo];
        for (int64_t j = 0; j < fs_nnames; j++) {
            if (mark[j] || (doomed && !fs_names[j].doomed)) continue;
            if (!fs_names_stand(&fs_names[i < j ? j : i], &fs_names[i < j ? i : j])) continue;
            mark[j] = 1;
            todo[ntodo++] = j;
            more++;
        }
    }
    free(todo);
    return more;
}

// Gives back what change `c` holds.
static void fs_names_free(SimNames *c) {
    for (int j = 0; j < c->nedits; j++) free(c->e[j].name);
    free(c->over);
}

// Records an op's name changes: `n` edits of `es` (names copied), a rename's two moving what they
// held between their directories. The directories they change are written again, so each doomed
// change the op stands on (`fs_names_stand`), or so with one revived, is unsynced again (the
// interpreter's `note_names`, decision 5416).
static void fs_note(int n, const SimEdit *es) {
    if (fs_nnames == fs_names_cap) {
        fs_names_cap = fs_names_cap ? fs_names_cap * 2 : 8;
        fs_names = (SimNames *)raw_grow(fs_names, (size_t)fs_names_cap, sizeof(SimNames));
    }
    SimNames c = {.nedits = n, .moved = {-1, -1}, .gone = -1, .by = fs_by};
    for (int i = 0; i < n; i++) {
        int is_dir = es[i].old >= 0 && fs_nodes[es[i].old].kind == SIM_DIR;
        // An entry's directory goes along: one renamed, or one a rename put in its place.
        if (is_dir && !(n == 2 && (i == 0 || es[1].swaps))) c.gone = es[i].old;
        else if (is_dir) {
            c.moved[i] = es[i].old;
            c.was[i] = es[i].dir;
            for (int64_t at = es[1 - i].dir;; at = fs_nodes[at].parent) {
                if ((c.nover & (c.nover - 1)) == 0)
                    c.over = (int64_t *)raw_grow(c.over, c.nover ? 2 * (size_t)c.nover : 1, sizeof(int64_t));
                c.over[c.nover++] = at;
                if (fs_nodes[at].parent == at) break;
            }
        }
        c.e[i] = es[i];
        c.e[i].name = (uint8_t *)raw_grow(NULL, es[i].len ? es[i].len : 1, 1);
        memcpy(c.e[i].name, es[i].name, es[i].len);
    }
    fs_names[fs_nnames++] = c;
    int doomed = 0;
    for (int64_t i = 0; i < fs_nnames; i++) doomed |= fs_names[i].doomed;
    if (!doomed) return;
    uint8_t *mark = (uint8_t *)raw_grow(NULL, (size_t)fs_nnames, 1);
    memset(mark, 0, (size_t)fs_nnames);
    mark[fs_nnames - 1] = 1;
    fs_names_spread(mark, 1);
    for (int64_t i = 0; i < fs_nnames; i++)
        if (mark[i]) fs_names[i].doomed = 0;
    free(mark);
}

// Whether an unsynced name change could link node `n` again: one whose entry held it.
static int fs_held(int64_t n) {
    for (int64_t i = 0; i < fs_nnames; i++)
        for (int j = 0; j < fs_names[i].nedits; j++)
            if (fs_names[i].e[j].old == n) return 1;
    return 0;
}

// The interpreter's `reclaim_node`: once nothing links node `n`, holds it open or could link it again,
// a file gives its bytes back, and a directory its entries, with what no other directory has and
// with the unsynced changes of them, of which no crash can show anything.
static void fs_reclaim(int64_t n) {
    int64_t *todo = NULL, ntodo = 0, cap = 0;
    for (;; n = todo[--ntodo]) {
        SimNode *x = &fs_nodes[n];
        if (!x->links && x->opens <= 0 && !fs_held(n)) {
            if (x->kind == SIM_FILE) {
                bytes_free(&x->data);
                fs_forget(x);
            } else if (x->kind == SIM_DIR) {
                if (cap < ntodo + x->nents + 2 * fs_nnames) {
                    cap = ntodo + x->nents + 2 * fs_nnames;
                    todo = (int64_t *)raw_grow(todo, (size_t)cap, sizeof(int64_t));
                }
                for (; x->nents > 0; x->nents--) {
                    SimEntry *e = &x->ents[x->nents - 1];
                    free(e->name);
                    fs_nodes[e->node].links--;
                    todo[ntodo++] = e->node;
                }
                int64_t left = 0;
                for (int64_t i = 0; i < fs_nnames; i++) {
                    SimNames c = fs_names[i];
                    c.nedits = 0;
                    for (int j = 0; j < fs_names[i].nedits; j++) {
                        SimEdit e = fs_names[i].e[j];
                        if (e.dir != n) {
                            c.e[c.nedits++] = e;
                            continue;
                        }
                        free(e.name);
                        if (e.old >= 0) todo[ntodo++] = e.old;
                    }
                    if (c.nedits > 0) fs_names[left++] = c;
                    else fs_names_free(&c);
                }
                fs_nnames = left;
            }
        }
        if (ntodo == 0) break;
    }
    free(todo);
}

// The interpreter's `unlink`: entry `name` leaves directory `d`, its node's status changes now
// (its link count, Linux's ctime; systems.md §27.10 review point 5), and it is reclaimed.
static void fs_unlink(int64_t d, const uint8_t *name, size_t n) {
    int64_t node = fs_remove_entry(d, name, n);
    if (node < 0) return;
    fs_nodes[node].links--;
    fs_nodes[node].changed = weir_rt_sim_wall();
    fs_reclaim(node);
}

// Takes the changes `mark` marks out of `fs_names`, keeping the rest in order: the taken ones,
// in order, in a new array of `*n`.
static SimNames *fs_names_take(const uint8_t *mark, int64_t *n) {
    SimNames *out = (SimNames *)raw_grow(NULL, (size_t)(fs_nnames ? fs_nnames : 1), sizeof(SimNames));
    int64_t k = 0, left = 0;
    for (int64_t i = 0; i < fs_nnames; i++) {
        if (mark[i]) out[k++] = fs_names[i];
        else fs_names[left++] = fs_names[i];
    }
    fs_nnames = left;
    *n = k;
    return out;
}

// The interpreter's `names_durable`: changes `cs`, taken out of `fs_names`, are durable, and
// each node only they held is reclaimed.
static void fs_names_durable(SimNames *cs, int64_t n) {
    for (int64_t i = 0; i < n; i++) {
        for (int j = 0; j < cs[i].nedits; j++)
            if (cs[i].e[j].old >= 0) fs_reclaim(cs[i].e[j].old);
        fs_names_free(&cs[i]);
    }
    free(cs);
}

// The interpreter's `undo_names`: changes `cs`, taken out of `fs_names`, are taken back, newest
// first: each entry gets back the node it held before, and each node an entry lost is reclaimed.
static void fs_names_undo(SimNames *cs, int64_t n) {
    int64_t *lost = (int64_t *)raw_grow(NULL, (size_t)(2 * n + 1), sizeof(int64_t));
    int64_t nlost = 0;
    for (int64_t i = n; i-- > 0;) {
        SimNames *c = &cs[i];
        for (int j = c->nedits; j-- > 0;) {
            SimEdit *e = &c->e[j];
            int64_t cur = fs_remove_entry(e->dir, e->name, e->len);
            if (e->old >= 0) fs_insert(e->dir, e->name, e->len, e->old);
            if (cur != e->old) {
                if (cur >= 0) {
                    fs_nodes[cur].links--;
                    lost[nlost++] = cur;
                }
                if (e->old >= 0) fs_nodes[e->old].links++;
            }
        }
        for (int j = 0; j < 2; j++)
            if (c->moved[j] >= 0) fs_nodes[c->moved[j]].parent = c->was[j];
        fs_names_free(c);
    }
    for (int64_t i = 0; i < nlost; i++) fs_reclaim(lost[i]);
    free(lost);
    free(cs);
}

// A sync of directory `d` (the interpreter's `names_synced`): the changes of its entries are
// durable, and so is each earlier one that a durable one stands on; a doomed one stays.
static void fs_names_synced(int64_t d) {
    if (fs_nnames == 0) return;
    uint8_t *mark = (uint8_t *)raw_grow(NULL, (size_t)fs_nnames, 1);
    for (int64_t i = fs_nnames; i-- > 0;) {
        mark[i] = (uint8_t)(!fs_names[i].doomed && fs_names_changed(&fs_names[i], d));
        for (int64_t j = i + 1; j < fs_nnames && !mark[i] && !fs_names[i].doomed; j++)
            mark[i] = (uint8_t)(mark[j] && fs_names_stand(&fs_names[j], &fs_names[i]));
    }
    int64_t n;
    SimNames *cs = fs_names_take(mark, &n);
    free(mark);
    fs_names_durable(cs, n);
}

// A path operand split at its last component (the interpreter's `Split`): `p[0..start)` leads to
// it, `p[start..end)` is it, `slash` when the path ends in `/`.
typedef struct SimPath {
    const uint8_t *p;
    size_t n, start, end;
    int slash;
} SimPath;

// R-Path clause 2's checks, in the interpreter's order: a NUL byte is EINVAL, an empty path
// ENOENT, an absolute one EXDEV.
static int sim_split(SimPath *s, const void *path, int64_t len) {
    const uint8_t *p = (const uint8_t *)path;
    size_t n = (size_t)len;
    if (n && memchr(p, 0, n)) return EINVAL;
    if (n == 0) return ENOENT;
    if (p[0] == '/') return EXDEV;
    size_t end = n;
    while (p[end - 1] == '/') end--;
    size_t start = end;
    while (start > 0 && p[start - 1] != '/') start--;
    *s = (SimPath){p, n, start, end, end < n};
    return 0;
}

// A last component no entry op may make, remove or rename: `.` or `..`.
static int sim_dots(const SimPath *s) {
    size_t k = s->end - s->start;
    const uint8_t *c = s->p + s->start;
    return (k == 1 && c[0] == '.') || (k == 2 && c[0] == '.' && c[1] == '.');
}

// Pushes `c` on `walk_todo` at its `*len`th.
static void todo_push(int64_t *len, SimPart c) {
    if (*len == todo_cap) {
        todo_cap = todo_cap ? todo_cap * 2 : 16;
        walk_todo = (SimPart *)raw_grow(walk_todo, (size_t)todo_cap, sizeof(SimPart));
    }
    walk_todo[(*len)++] = c;
}

// Pushes the components of `p[0..n)`, split at `/` (empty ones kept, as a walk skips them), on
// `walk_todo` from its `*len`th, so that the first is taken next.
static void todo_push_path(int64_t *len, const uint8_t *p, size_t n) {
    for (size_t end = n;;) {
        size_t start = end;
        while (start > 0 && p[start - 1] != '/') start--;
        todo_push(len, (SimPart){p + start, end - start});
        if (start == 0) return;
        end = start - 1;
    }
}

// A walk's end at a missing last component (`sim_resolve`), which its directory could take: bare,
// or followed by a slash, so that only a directory could be made there (`Walked::AbsentDir`).
enum { SIM_ABSENT = -1, SIM_ABSENT_DIR = -2 }; // negative, below every errno

// The 41st link one walk meets is ELOOP (Linux's 40, the interpreter's `MAX_LINKS`).
#define SIM_MAX_LINKS 40

// The interpreter's `fs_resolve`: from directory `dir` along the components of `p[0..n)`. A
// slash, `.` or `..` after a name needs a directory there (ENOTDIR), a trailing slash being a last
// empty component; empty ones and `.` are skipped. `..` steps back but never above `dir` (EXDEV);
// a name goes down, ENOENT when missing with a name after it. A link is followed (`follow` 0
// leaves a last component's, unless a slash follows it): its target's components go before the
// rest, an absolute target is EXDEV, the 41st link ELOOP. 0 with `*out` the node reached;
// SIM_ABSENT or SIM_ABSENT_DIR with `*out` the directory and `*name` (`*k` bytes, in the path or a
// link's target) the missing last component; else the errno. To a creation (`create`) a last name a
// slash follows, the operand's or a link's, is EISDIR once its directory is reached, whatever the
// name holds (Linux's `open_last_lookups`).
static int sim_resolve(int64_t dir, const uint8_t *p, size_t n, int follow, int create, int64_t *out,
                       const uint8_t **name, size_t *k) {
    if (walk_cap == 0) {
        walk_cap = 16;
        walk_stack = (int64_t *)raw_grow(NULL, (size_t)walk_cap, sizeof(int64_t));
    }
    int64_t depth = 0, todo = 0, links = 0;
    walk_stack[depth++] = dir;
    todo_push_path(&todo, p, n);
    while (todo > 0) {
        SimPart c = walk_todo[--todo];
        int64_t cur = walk_stack[depth - 1];
        if (fs_nodes[cur].kind != SIM_DIR) return ENOTDIR;
        if (c.n == 0 || (c.n == 1 && c.p[0] == '.')) continue;
        if (c.n == 2 && c.p[0] == '.' && c.p[1] == '.') {
            if (depth == 1) return EXDEV;
            depth--;
            continue;
        }
        // What follows the name: nothing, only slashes, or another name.
        int slashed = 0, named = 0;
        for (int64_t i = 0; i < todo; i++) {
            if (walk_todo[i].n == 0) slashed = 1;
            else named = 1;
        }
        if (create && slashed && !named) return EISDIR;
        int64_t next = fs_lookup(cur, c.p, c.n);
        if (next < 0) {
            if (named) return ENOENT;
            *out = cur;
            *name = c.p;
            *k = c.n;
            return slashed ? SIM_ABSENT_DIR : SIM_ABSENT;
        }
        if (fs_nodes[next].kind == SIM_LINK && (follow || slashed || named)) {
            if (++links > SIM_MAX_LINKS) return ELOOP;
            const WeirBytes *t = &fs_nodes[next].data;
            if (t->p[0] == '/') return EXDEV;
            todo_push_path(&todo, t->p, t->len);
            continue;
        }
        if (depth == walk_cap) {
            walk_cap *= 2;
            walk_stack = (int64_t *)raw_grow(walk_stack, (size_t)walk_cap, sizeof(int64_t));
        }
        walk_stack[depth++] = next;
    }
    *out = walk_stack[depth - 1];
    return 0;
}

// The interpreter's `fs_walk`: `sim_resolve` following every link, a missing last component
// ENOENT too.
static int sim_walk(int64_t dir, const uint8_t *p, size_t n, int64_t *out) {
    const uint8_t *name;
    size_t k;
    int err = sim_resolve(dir, p, n, 1, 0, out, &name, &k);
    return err < 0 ? ENOENT : err;
}

// The interpreter's `parent`: the directory what leads to `s`'s last component reaches from
// `dir`; ENOTDIR when it is a file.
static int sim_parent(int64_t dir, const SimPath *s, int64_t *out) {
    int err = sim_walk(dir, s->p, s->start, out);
    if (!err && fs_nodes[*out].kind != SIM_DIR) err = ENOTDIR;
    return err;
}

// A new descriptor of file `node`, for the access `flags` ask, owing the error no description
// has reported yet (Linux since 4.16).
static int64_t desc_file(int64_t node, int64_t flags) {
    int64_t fd = desc_new(DESC_FILE);
    WeirDesc *d = desc_of(fd);
    d->node = node;
    d->read = (flags & WEIR_DEV_O_READ) != 0;
    d->write = (flags & WEIR_DEV_O_WRITE) != 0;
    d->append = (flags & WEIR_DEV_O_APPEND) != 0;
    d->unsynced = (flags & WEIR_DEV_O_UNSYNCED) != 0;
    d->failed = fs_nodes[node].failed;
    return fd;
}

static int64_t desc_dir(int64_t node) {
    int64_t fd = desc_new(DESC_DIR);
    WeirDesc *d = desc_of(fd);
    d->node = node;
    d->failed = fs_nodes[node].failed;
    return fd;
}

// The directory node an op's directory operand names, or -1 for any other descriptor (ENOTDIR);
// a closed one is ill.
static int64_t sim_dir_arg(const WeirPending *p) {
    const WeirDesc *d = desc_of(pending_fd(p));
    return d->kind == DESC_DIR ? d->node : -1;
}

// OPENAT (the interpreter's `fs_open` and `sim_open`): the flags, then the path, then the
// directory operand; then the walk, which follows a last link too: a dangling one with
// CREATE makes its target, as Linux's O_CREAT does (decision 11505), unless that ends in `/`. With
// NOFOLLOW it does not, nor with CREATE and EXCL, which find the name taken by a link.
static int sim_open(const WeirPending *p, int64_t *val) {
    int64_t dir = sim_dir_arg(p), f = p->x;
    SimPath s;
    int err = sim_split(&s, p->b, p->len);
    if (err) return err;
    if (dir < 0) return ENOTDIR;
    int64_t n;
    const uint8_t *name;
    size_t k;
    int excl = (f & WEIR_DEV_O_CREATE) && (f & WEIR_DEV_O_EXCL);
    int create = (f & WEIR_DEV_O_CREATE) != 0;
    err = sim_resolve(dir, s.p, s.n, !excl && !(f & WEIR_DEV_O_NOFOLLOW), create, &n, &name, &k);
    if (err < 0 && !create) return ENOENT;
    if (err == SIM_ABSENT) {
        int64_t par = n;
        if (!fs_nodes[par].links) return ENOENT;
        n = fs_node_new(SIM_FILE, 0, (uint32_t)p->y);
        fs_nodes[n].opens = 1;
        fs_insert(par, name, k, n);
        fs_stamp(par);
        fs_note(1, &(SimEdit){par, (uint8_t *)name, k, -1, 0});
        *val = desc_file(n, f);
        return 0;
    }
    if (err) return err;
    if (excl) return EEXIST;
    SimNode *x = &fs_nodes[n];
    if (x->kind == SIM_LINK) return f & WEIR_DEV_O_DIR ? ENOTDIR : ELOOP;
    if (x->kind == SIM_DIR) {
        if (f & (WEIR_DEV_O_WRITE | WEIR_DEV_O_MAP)) return EISDIR;
        *val = desc_dir(n);
        return 0;
    }
    if (f & WEIR_DEV_O_DIR) return ENOTDIR;
    x->opens++;
    if (f & WEIR_DEV_O_TRUNC) {
        // A truncation is durable at once: no sync takes it back (systems.md §21.14).
        bytes_free(&x->data);
        fs_forget(x);
        fs_stamp(n);
    }
    *val = desc_file(n, f);
    if (f & WEIR_DEV_O_MAP) {
        // The snapshot is the file's bytes now, whatever later writes do (R-Path clause 6).
        if (x->data.len) bytes_append(&desc_of(*val)->snap, x->data.p, x->data.len);
        *val |= SIM_MAP_TAG;
    }
    return 0;
}

// MKDIRAT and REMOVEAT (the interpreter's `fs_entry_op`): the path, its last component, then the
// directory operand. Neither follows a last link: REMOVEAT removes the link itself.
static int sim_entry(const WeirPending *p) {
    int64_t dir = sim_dir_arg(p);
    SimPath s;
    int err = sim_split(&s, p->b, p->len);
    if (err) return err;
    if (sim_dots(&s)) return EINVAL;
    if (dir < 0) return ENOTDIR;
    int64_t par;
    err = sim_parent(dir, &s, &par);
    if (err) return err;
    const uint8_t *name = s.p + s.start;
    size_t k = s.end - s.start;
    int64_t n = fs_lookup(par, name, k);
    if (p->op == WEIR_DEV_MKDIRAT) {
        if (n >= 0) return EEXIST;
        if (!fs_nodes[par].links) return ENOENT;
        n = fs_node_new(SIM_DIR, par, (uint32_t)p->x);
        fs_insert(par, name, k, n);
        fs_stamp(par);
        fs_note(1, &(SimEdit){par, (uint8_t *)name, k, -1, 0});
        return 0;
    }
    if (n < 0) return ENOENT;
    int is_dir = fs_nodes[n].kind == SIM_DIR;
    if (!is_dir && s.slash) return ENOTDIR;
    if (is_dir && fs_nodes[n].nents > 0) return ENOTEMPTY;
    fs_note(1, &(SimEdit){par, (uint8_t *)name, k, n, 0});
    fs_unlink(par, name, k);
    fs_stamp(par);
    return 0;
}

// RENAMEAT's and LINKAT's two paths, each of an entry, and the directory they start at.
static int sim_two(const WeirPending *p, SimPath *f, SimPath *t, int64_t *dir) {
    *dir = sim_dir_arg(p);
    int err = sim_split(f, p->b, p->len);
    if (!err) err = sim_split(t, p->b2, p->len2);
    if (err) return err;
    if (sim_dots(f) || sim_dots(t)) return EINVAL;
    return *dir < 0 ? ENOTDIR : 0;
}

// LINKAT (the interpreter's `sim_link`): what `from` names, its last link followed only through a
// trailing `/`, has the name `to` too.
static int sim_link(const WeirPending *p) {
    SimPath f, t;
    int64_t dir, n, par;
    int err = sim_two(p, &f, &t, &dir);
    if (err) return err;
    const uint8_t *name;
    size_t k;
    err = sim_resolve(dir, f.p, f.n, 0, 0, &n, &name, &k);
    if (err) return err < 0 ? ENOENT : err;
    err = sim_parent(dir, &t, &par);
    if (err) return err;
    name = t.p + t.start;
    k = t.end - t.start;
    if (fs_lookup(par, name, k) >= 0) return EEXIST;
    if (t.slash || !fs_nodes[par].links) return ENOENT;
    if (fs_nodes[n].kind == SIM_DIR) return EPERM;
    fs_insert(par, name, k, n);
    fs_stamp(par);
    fs_note(1, &(SimEdit){par, (uint8_t *)name, k, -1, 0});
    fs_nodes[n].links++;
    fs_nodes[n].changed = weir_rt_sim_wall();
    return 0;
}

// Whether directory `d` is `top` or beneath it.
static int fs_beneath_dir(int64_t d, int64_t top) {
    for (;; d = fs_nodes[d].parent) {
        if (d == top) return 1;
        if (fs_nodes[d].kind != SIM_DIR || fs_nodes[d].parent == d) return 0;
    }
}

// RENAMEAT's exchange of the entry `f` of `fp`, node `n`, and the entry `t` of `tp`, node `o`.
static int sim_exchange(int64_t fp, const SimPath *f, int64_t n, int64_t tp, const SimPath *t, int64_t o) {
    int nd = fs_nodes[n].kind == SIM_DIR, od = fs_nodes[o].kind == SIM_DIR;
    // Neither moves beneath itself.
    if ((nd && fs_beneath_dir(tp, n)) || (od && fs_beneath_dir(fp, o))) return EINVAL;
    if ((t->slash && !od) || (f->slash && !nd)) return ENOTDIR;
    if (n == o) return 0;
    const uint8_t *fname = f->p + f->start, *tname = t->p + t->start;
    size_t fk = f->end - f->start, tk = t->end - t->start;
    SimEdit es[2] = {{fp, (uint8_t *)fname, fk, n, 0}, {tp, (uint8_t *)tname, tk, o, 1}};
    fs_note(2, es);
    fs_remove_entry(fp, fname, fk);
    fs_remove_entry(tp, tname, tk);
    fs_insert(tp, tname, tk, n);
    fs_insert(fp, fname, fk, o);
    if (nd) fs_nodes[n].parent = tp;
    if (od) fs_nodes[o].parent = fp;
    fs_nodes[n].changed = fs_nodes[o].changed = weir_rt_sim_wall();
    fs_stamp(fp);
    fs_stamp(tp);
    return 0;
}

// RENAMEAT (the interpreter's `fs_rename` and `sim_rename`): a link moves as a file does.
static int sim_rename(const WeirPending *p) {
    SimPath f, t;
    int64_t dir, fp, tp;
    int err = sim_two(p, &f, &t, &dir);
    if (err) return err;
    // Both directories are reached before either name is looked up, as Linux does it.
    err = sim_parent(dir, &f, &fp);
    if (!err) err = sim_parent(dir, &t, &tp);
    if (err) return err;
    const uint8_t *fname = f.p + f.start, *tname = t.p + t.start;
    size_t fk = f.end - f.start, tk = t.end - t.start;
    int64_t n = fs_lookup(fp, fname, fk);
    if (n < 0) return ENOENT;
    int64_t old = fs_lookup(tp, tname, tk);
    if (p->x == WEIR_DEV_RENAME_NOREPLACE && old >= 0) return EEXIST;
    if (p->x == WEIR_DEV_RENAME_EXCHANGE) return old < 0 ? ENOENT : sim_exchange(fp, &f, n, tp, &t, old);
    int is_dir = fs_nodes[n].kind == SIM_DIR;
    // A directory may not move beneath itself, and what a node is in is no name to give it.
    if (is_dir && fs_beneath_dir(tp, n)) return EINVAL;
    if (old >= 0 && fs_beneath_dir(fp, old)) return ENOTEMPTY;
    if (!is_dir && (f.slash || t.slash)) return ENOTDIR;
    if (old == n) return 0;
    if (old >= 0) {
        const SimNode *o = &fs_nodes[old];
        int old_dir = o->kind == SIM_DIR;
        if (old_dir && !is_dir) return EISDIR;
        if (!old_dir && is_dir) return ENOTDIR;
        if (old_dir && o->nents > 0) return ENOTEMPTY;
    } else if (!fs_nodes[tp].links) {
        return ENOENT;
    }
    SimEdit es[2] = {{fp, (uint8_t *)fname, fk, n, 0}, {tp, (uint8_t *)tname, tk, old, 0}};
    fs_note(2, es);
    if (old >= 0) fs_unlink(tp, tname, tk);
    fs_remove_entry(fp, fname, fk);
    fs_insert(tp, tname, tk, n);
    if (is_dir) fs_nodes[n].parent = tp;
    fs_nodes[n].changed = weir_rt_sim_wall();
    fs_stamp(fp);
    fs_stamp(tp);
    return 0;
}

// LIST (the interpreter's `fs_list`): the entries from the `at`th, each its kind byte (its node's
// `SimKind`, systems.md §27.4), its name and a NUL, as many as fit whole in the buffer; ERANGE
// when the first does not.
static int sim_list(const WeirPending *p, int64_t *val) {
    int64_t dir = sim_dir_arg(p);
    if (dir < 0) return ENOTDIR;
    const SimNode *d = &fs_nodes[dir];
    uint64_t at = (uint64_t)p->x, used = 0, count = 0;
    for (uint64_t i = at; i < (uint64_t)d->nents; i++) {
        const SimEntry *e = &d->ents[i];
        if (used + e->len + 2 > (uint64_t)p->len) break;
        uint8_t *out = (uint8_t *)p->b + used;
        out[0] = (uint8_t)fs_nodes[e->node].kind;
        memcpy(out + 1, e->name, e->len);
        out[1 + e->len] = 0;
        used += e->len + 2;
        count++;
    }
    if (count == 0 && at < (uint64_t)d->nents) return ERANGE;
    *val = (int64_t)count;
    return 0;
}

// A metadata record (systems.md §27.3, `WEIR_DEV_STAT_FIELDS`) into `b`: every field holds (the
// full mask), no owner, device or rdev, blocks of 512 bytes, the four times split into seconds
// and nanoseconds as the interpreter's `Stat::encode` splits them.
static void sim_put_record(uint8_t *b, uint32_t mode, uint64_t nlink, uint64_t ino, uint64_t size,
                           const int64_t times[4]) {
    memset(b, 0, WEIR_DEV_STAT_LEN);
#define PUT(f, v) weir_dev_put_le(b, WEIR_DEV_STAT_##f, WEIR_DEV_STAT_##f##_W, (uint64_t)(v))
    PUT(MASK, WEIR_DEV_STAT_MASK_ALL);
    PUT(MODE, mode);
    PUT(NLINK, nlink);
    PUT(BLKSIZE, 4096);
    PUT(INO, ino);
    PUT(SIZE, size);
    PUT(BLOCKS, (size + 511) / 512);
    const int at[4][2] = {{WEIR_DEV_STAT_ATIME_SEC, WEIR_DEV_STAT_ATIME_NSEC},
                          {WEIR_DEV_STAT_MTIME_SEC, WEIR_DEV_STAT_MTIME_NSEC},
                          {WEIR_DEV_STAT_CTIME_SEC, WEIR_DEV_STAT_CTIME_NSEC},
                          {WEIR_DEV_STAT_BTIME_SEC, WEIR_DEV_STAT_BTIME_NSEC}};
    for (int i = 0; i < 4; i++) {
        int64_t sec = times[i] / 1000000000, nsec = times[i] % 1000000000;
        if (nsec < 0) {
            sec--;
            nsec += 1000000000;
        }
        weir_dev_put_le(b, at[i][0], WEIR_DEV_STAT_ATIME_SEC_W, (uint64_t)sec);
        weir_dev_put_le(b, at[i][1], WEIR_DEV_STAT_ATIME_NSEC_W, (uint64_t)nsec);
    }
#undef PUT
}

// Node `n`'s record (the interpreter's `record`): the permissions it was made with, no umask, a
// directory's link count 2 and one per subdirectory, a node no entry names any more 0 (Linux's,
// systems.md §27.10 review point 5), a link's size its target's length, access time its
// modification time.
static void sim_record(int64_t n, uint8_t *b) {
    const SimNode *x = &fs_nodes[n];
    uint64_t nlink = (uint64_t)x->links, size = x->data.len;
    if (x->kind == SIM_DIR) {
        if (nlink) nlink = 2;
        for (int64_t i = 0; i < x->nents; i++) nlink += fs_nodes[x->ents[i].node].kind == SIM_DIR;
        size = 0;
    }
    // Access time stays at birth, as on a `noatime` mount (the interpreter's `Meta`).
    const int64_t times[4] = {x->born, x->modified, x->changed, x->born};
    sim_put_record(b, (uint32_t)x->kind << 12 | x->mode, nlink, (uint64_t)x->ino, size, times);
}

// STATAT (the interpreter's `fs_statat`): the path, then the directory operand, then the walk,
// a trailing `/` following the last link whatever `follow` says; ERANGE when the record does not
// fit, after the walk.
static int sim_statat(const WeirPending *p) {
    int64_t dir = sim_dir_arg(p);
    SimPath s;
    int err = sim_split(&s, p->b, p->len);
    if (err) return err;
    if (dir < 0) return ENOTDIR;
    int64_t n;
    const uint8_t *name;
    size_t k;
    err = sim_resolve(dir, s.p, s.n, p->x == 1, 0, &n, &name, &k);
    if (err < 0) return ENOENT;
    if (err) return err;
    if ((uint64_t)p->len2 < WEIR_DEV_STAT_LEN) return ERANGE;
    sim_record(n, (uint8_t *)p->b2);
    return 0;
}

// READLINKAT: the whole path resolved, its last link followed only through a trailing `/`, as
// Linux resolves it: ENOENT for a missing name, ENOTDIR for a node not a directory reached through
// the `/`, EINVAL for anything but a link (`.`, `x/..`, a link to a directory with `/`); ERANGE
// when the target does not fit with a byte to spare.
static int sim_readlink(const WeirPending *p, int64_t *val) {
    int64_t dir = sim_dir_arg(p);
    SimPath s;
    int err = sim_split(&s, p->b, p->len);
    if (err) return err;
    if (dir < 0) return ENOTDIR;
    int64_t n;
    const uint8_t *name;
    size_t k;
    err = sim_resolve(dir, s.p, s.n, 0, 0, &n, &name, &k);
    if (err < 0) return ENOENT;
    if (err) return err;
    const SimNode *x = &fs_nodes[n];
    if (x->kind != SIM_LINK) return EINVAL;
    if (x->data.len >= (uint64_t)p->len2) return ERANGE;
    memcpy(p->b2, x->data.p, x->data.len);
    *val = (int64_t)x->data.len;
    return 0;
}

// SYMLINKAT (the interpreter's `fs_symlinkat`): a target of PATH_MAX (4096) bytes or more is
// ENAMETOOLONG first, as symlink(2) answers; then the target checked as a path but never
// resolved, the path, its last component, the directory operand; a name change as a creation is.
static int sim_symlink(const WeirPending *p) {
    int64_t dir = sim_dir_arg(p);
    if (p->len >= 4096) return ENAMETOOLONG;
    SimPath t, s;
    int err = sim_split(&t, p->b, p->len);
    if (!err) err = sim_split(&s, p->b2, p->len2);
    if (err) return err;
    if (sim_dots(&s)) return EINVAL;
    if (dir < 0) return ENOTDIR;
    int64_t par;
    err = sim_parent(dir, &s, &par);
    if (err) return err;
    const uint8_t *name = s.p + s.start;
    size_t k = s.end - s.start;
    if (fs_lookup(par, name, k) >= 0) return EEXIST;
    if (!fs_nodes[par].links || s.slash) return ENOENT;
    int64_t n = fs_node_new(SIM_LINK, par, 0777);
    bytes_append(&fs_nodes[n].data, (const uint8_t *)p->b, (size_t)p->len);
    fs_insert(par, name, k, n);
    fs_stamp(par);
    fs_note(1, &(SimEdit){par, (uint8_t *)name, k, -1, 0});
    return 0;
}

// SET_SIZE (the interpreter's `fs_set_size`): unsynced as a write is. The tree has no blocks to
// reserve.
static int sim_set_size(const WeirPending *p) {
    WeirDesc *d = desc_of(pending_fd(p));
    if (d->kind != DESC_FILE || !d->write) return EINVAL;
    uint64_t len = (uint64_t)p->x;
    if (len > SIM_MAX_FILE_BYTES) exit_inconclusive("memory limit exhausted");
    SimNode *x = &fs_nodes[d->node];
    size_t before = x->data.len;
    if (len != before) {
        size_t lo = len < before ? (size_t)len : before, n = before - lo;
        uint8_t *old = NULL;
        if (n) {
            old = (uint8_t *)raw_grow(NULL, n, 1);
            memcpy(old, x->data.p + lo, n);
        }
        fs_push_write(x, (SimWrite){(int64_t)lo, 0, (int64_t)before, (int64_t)len, old, (int64_t)n, 0, fs_by});
        bytes_resize(&x->data, (size_t)len);
        d->dirty = 1;
    }
    fs_stamp(d->node);
    return 0;
}

// LOCK (the interpreter's `fs_lock`): a descriptor refused loses the lock it had, as Linux's flock
// has it.
static int sim_lock(const WeirPending *p) {
    WeirDesc *d = desc_of(pending_fd(p));
    if (d->kind == DESC_DIR) return EISDIR;
    if (d->kind != DESC_FILE) return EINVAL;
    int refused = 0;
    for (int64_t i = desc_first; i >= 0; i = descs[i].after) {
        const WeirDesc *o = &descs[i];
        // Two locks go together where neither is exclusive.
        if (o != d && o->kind == DESC_FILE && o->node == d->node && o->lock && p->x &&
            o->lock + p->x > 2 * WEIR_DEV_LOCK_SHARED)
            refused = 1;
    }
    d->lock = refused ? WEIR_DEV_LOCK_NONE : p->x;
    return refused ? EAGAIN : 0;
}

// The errno `pread`/`pwrite` give descriptor `d` before any byte moves (the interpreter's
// `positional_err`, past its offset check): one not opened for the access is EBADF, a directory
// EISDIR to a read, any other descriptor ESPIPE.
static int sim_positional_err(const WeirDesc *d, int write) {
    switch (d->kind) {
    case DESC_FILE:
        return (write ? !d->write : !d->read) ? EBADF : 0;
    case DESC_DIR:
        return write ? EBADF : EISDIR;
    default:
        return ESPIPE;
    }
}

// Whether connection end `c` is gone as Linux's TCP sees it: reset, or both directions closed
// (its writing shut and its peer's closed or shut): `op_shutdown` and the peer's name answer
// ENOTCONN then (systems.md §27.10 review point 8).
static int conn_gone(const WeirDesc *c) {
    return c->reset || (c->shut_write && (c->peer_closed || c->peer_done));
}

// Closes the open descriptor `fd` (the interpreter's `close_fd`): a connection's peer sees end of
// file, a listener's queued server halves close with it, and a file nothing names any more gives
// its bytes back.
// ---- Simulated children (systems.md §28.1; the interpreter's src/interp/child.rs) ----
//
// A program of the simulated tree is a script the device plays. A child runs ahead of the device's
// clock: what it does is a function of its script, its input and the signals it gets, so each write
// is kept with the instant it was made at and the clock alone says what is there. A signal that ends
// it takes back what it had not done yet.

// The bytes one write put at the end of an output, and when.
typedef struct SimWritten {
    int64_t at;
    size_t n;
} SimWritten;

typedef struct SimProc {
    WeirBytes text;       // its script after the first line; its next step is at `pos`
    size_t pos;
    int64_t at;           // when that step runs, or the last ran
    WeirBytes args, vars; // what `args` and `env` write
    WeirBytes out[2];     // its output's and its errors' bytes, unread
    SimWritten *when[2];  // of the writes that have some there, oldest first
    size_t nwhen[2], when_cap[2];
    int held[3];          // its streams that are pipes whose end the child descriptor has
    int read[2];          // its outputs that are pipes this side still has an end of
    int errors;           // the output its errors go to: 1, or 0 where that is its output
    WeirBytes input;      // unread
    int fed;              // nobody can write to its input any more
    int64_t trapped, left, end; // when it began to ignore SIGTERM, left one behind, ended; INT64_MAX
    int64_t status;
    int group, turn;      // `turn`: the output a receive reads first next
} SimProc;

static SimProc *procs = NULL;
static int64_t nprocs = 0, procs_cap = 0;

typedef enum { STEP_OUT, STEP_ERR, STEP_FILL_OUT, STEP_FILL_ERR, STEP_ARGS, STEP_ENV, STEP_CAT, STEP_SLEEP,
               STEP_TRAP, STEP_HANG, STEP_LEAVE, STEP_EXIT, STEP_KILL, STEP_NONE } SimStepKind;

static const struct {
    const char *word;
    int64_t most; // the number it takes; 0 no operand, -1 any text
} sim_steps[STEP_NONE] = {
    {"out", -1},       {"err", -1},  {"fill out", SIM_MAX_FILE_BYTES}, {"fill err", SIM_MAX_FILE_BYTES},
    {"args", 0},       {"env", 0},   {"cat", 0},                       {"sleep", INT64_MAX},
    {"trap", 0},       {"hang", 0},  {"leave", 0},                     {"exit", 255},
    {"kill", 64},
};

typedef struct SimStep {
    SimStepKind kind;
    int64_t n;
    const uint8_t *text; // the operand, `len` bytes
    size_t len;
} SimStep;

// The step at `*pos` of the script `t`, which `*pos` moves past: 1, 0 at the end, -1 for a line that
// is no step.
static int sim_step(const WeirBytes *t, size_t *pos, SimStep *s) {
    while (*pos < t->len && t->p[*pos] == '\n') ++*pos;
    if (*pos >= t->len) return 0;
    const uint8_t *b = t->p + *pos;
    size_t n = 0;
    while (*pos + n < t->len && b[n] != '\n') n++;
    *pos += n < t->len - *pos ? n + 1 : n;
    for (int k = 0; k < STEP_NONE; k++) {
        size_t w = strlen(sim_steps[k].word);
        if (n < w || memcmp(b, sim_steps[k].word, w) != 0 || (n > w && b[w] != ' ')) continue;
        *s = (SimStep){(SimStepKind)k, 0, b + (n > w ? w + 1 : w), n > w ? n - w - 1 : 0};
        if (sim_steps[k].most < 0) return 1;
        if (sim_steps[k].most == 0) return s->len == 0 ? 1 : -1;
        if (s->len == 0) return -1;
        for (size_t i = 0; i < s->len; i++) {
            int d = s->text[i] - '0';
            if (d < 0 || d > 9 || __builtin_mul_overflow(s->n, 10, &s->n) ||
                __builtin_add_overflow(s->n, d, &s->n) || s->n > sim_steps[k].most)
                return -1;
        }
        return 1;
    }
    return -1;
}

// Room in output `k` for `n` bytes written now, or null where nobody reads it or there are none.
static uint8_t *proc_write(SimProc *c, int k, size_t n) {
    if (!c->read[k] || n == 0) return NULL;
    if (c->nwhen[k] == c->when_cap[k]) {
        c->when_cap[k] = c->when_cap[k] ? c->when_cap[k] * 2 : 4;
        c->when[k] = (SimWritten *)raw_grow(c->when[k], c->when_cap[k], sizeof(SimWritten));
    }
    c->when[k][c->nwhen[k]++] = (SimWritten){c->at, n};
    size_t at = c->out[k].len;
    bytes_grow(&c->out[k], at + n);
    return c->out[k].p + at;
}

static void proc_say(SimProc *c, int k, const uint8_t *b, size_t n) {
    uint8_t *to = proc_write(c, k, n);
    if (to) memcpy(to, b, n);
}

// Runs `c` as far as its input lets it.
static void proc_run(SimProc *c) {
    while (c->end == INT64_MAX) {
        size_t pos = c->pos;
        SimStep s = {STEP_EXIT, 0, NULL, 0};
        sim_step(&c->text, &pos, &s); // `sim_spawn` read each; past the last it exits with 0
        uint8_t *to;
        switch (s.kind) {
        case STEP_OUT:
        case STEP_ERR:
            if ((to = proc_write(c, s.kind == STEP_ERR ? c->errors : 0, s.len + 1))) {
                memcpy(to, s.text, s.len);
                to[s.len] = '\n';
            }
            break;
        case STEP_FILL_OUT:
        case STEP_FILL_ERR:
            if ((to = proc_write(c, s.kind == STEP_FILL_ERR ? c->errors : 0, (size_t)s.n)))
                memset(to, 'x', (size_t)s.n);
            break;
        case STEP_ARGS:
            proc_say(c, 0, c->args.p, c->args.len);
            break;
        case STEP_ENV:
            proc_say(c, 0, c->vars.p, c->vars.len);
            break;
        case STEP_CAT:
            proc_say(c, 0, c->input.p, c->input.len);
            c->input.len = 0;
            if (!c->fed) return;
            break;
        case STEP_SLEEP:
            if (__builtin_add_overflow(c->at, s.n, &c->at)) c->at = INT64_MAX;
            break;
        case STEP_TRAP:
            if (c->trapped == INT64_MAX) c->trapped = c->at;
            break;
        case STEP_LEAVE:
            if (c->left == INT64_MAX) c->left = c->at;
            break;
        case STEP_HANG:
            return;
        default:
            c->end = c->at;
            c->status = s.kind == STEP_KILL ? 256 + (s.n ? s.n : 1) : s.n;
        }
        c->pos = pos;
    }
}

// Bytes for the input of `c` came now, or its end (`b` null).
static void proc_feed(SimProc *c, const uint8_t *b, size_t n) {
    if (b) bytes_append(&c->input, b, n);
    else c->fed = 1;
    size_t pos = c->pos;
    SimStep s;
    // Only a read of it waits.
    if (c->end == INT64_MAX && sim_step(&c->text, &pos, &s) == 1 && s.kind == STEP_CAT) {
        if (sim_clock > c->at) c->at = sim_clock;
        proc_run(c);
    }
}

// How many of `most` bytes of output `k` are there now.
static size_t proc_there(const SimProc *c, int k, size_t most) {
    size_t n = 0;
    for (size_t i = 0; i < c->nwhen[k] && c->when[k][i].at <= sim_clock && n < most; i++) n += c->when[k][i].n;
    return n < most ? n : most;
}

// Takes the first `n` bytes of output `k`, which are there.
static void proc_take(SimProc *c, int k, uint8_t *to, size_t n) {
    if (n) memcpy(to, c->out[k].p, n);
    bytes_drop(&c->out[k], n);
    size_t gone = 0;
    while (n > 0) {
        SimWritten *w = &c->when[k][gone];
        size_t m = n < w->n ? n : w->n;
        w->n -= m;
        n -= m;
        if (w->n == 0) gone++;
    }
    if (gone) {
        c->nwhen[k] -= gone;
        memmove(c->when[k], c->when[k] + gone, c->nwhen[k] * sizeof(SimWritten));
    }
}

// Signal `sig` ends `c` now, or does nothing. What it had not done by now it does not do.
static void proc_signal(SimProc *c, int64_t sig) {
    // SIGCHLD, SIGCONT, the stops, SIGURG and SIGWINCH end none.
    if ((sig >= 17 && sig <= 23) || sig == 28 || (sig == SIGTERM && c->trapped <= sim_clock)) return;
    if (c->end <= sim_clock) return;
    for (int k = 0; k < 2; k++) {
        size_t i = 0, n = 0;
        while (i < c->nwhen[k] && c->when[k][i].at <= sim_clock) n += c->when[k][i++].n;
        c->nwhen[k] = i;
        c->out[k].len = n;
    }
    if (c->left > sim_clock) c->left = INT64_MAX;
    c->end = sim_clock;
    c->status = 256 + sig;
}

// When there is something of output `k`: INT64_MAX with nothing written.
static int64_t proc_from(const SimProc *c, int k) { return c->nwhen[k] ? c->when[k][0].at : INT64_MAX; }

// When a receive from child or pipe `d` is answered, INT64_MAX where nothing it does by itself will: of
// a child its next write to a pipe nobody took, or its end; of a pipe its next write, or its end
// where the child left nobody with the other side.
// A child that runs is late from `until` on, whatever it wrote.
static int64_t child_comes(const WeirDesc *d, int64_t until) {
    const SimProc *c = &procs[d->proc];
    if (d->kind == DESC_PIPE) {
        if (d->stream == 0) return INT64_MAX;
        int64_t at = proc_from(c, d->stream - 1);
        return at != INT64_MAX || c->left != INT64_MAX ? at : c->end;
    }
    int64_t at = c->end;
    for (int k = 0; k < 2; k++) {
        int64_t from = proc_from(c, k);
        if (c->held[k + 1] && from < at && from < until && sim_clock < until) at = from;
    }
    return at;
}

int64_t weir_rt_sim_comes(const WeirPending *p) {
    if (p->op != WEIR_DEV_RECV && !(p->op == WEIR_DEV_POLL && (p->x & WEIR_DEV_POLLIN))) return INT64_MAX;
    const WeirDesc *d = desc_open(pending_fd(p));
    if (!d || (d->kind != DESC_CHILD && d->kind != DESC_PIPE)) return INT64_MAX;
    if (p->op == WEIR_DEV_POLL && weir_dev_operand_err(p->op, p->x, p->y, NULL, 0, NULL, 0)) return INT64_MAX;
    return child_comes(d, p->op == WEIR_DEV_RECV ? p->x : INT64_MAX);
}

static uint32_t sim_u32(const uint8_t *b) {
    return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

// Appends `n` strings of `b[*at..len)` to `to`, a line each, `*at` moving past them; whether they
// are there.
static int sim_strings(const uint8_t *b, size_t len, size_t *at, uint32_t n, WeirBytes *to) {
    for (; n; n--) {
        const uint8_t *end = *at < len ? (const uint8_t *)memchr(b + *at, 0, len - *at) : NULL;
        if (!end) return 0;
        bytes_append(to, b + *at, (size_t)(end - (b + *at)));
        bytes_append(to, (const uint8_t *)"\n", 1);
        *at = (size_t)(end - b) + 1;
    }
    return 1;
}

// SPAWN of the record `b` (rt_dev.h): 0 and the child descriptor in `*v`, or its errno.
// Whether `p` is an op of a descriptor itself, which what finds programs and a program it found refuse,
// as the kernel does those of `open`'s O_PATH.
static int sim_opaque(const WeirPending *p) {
    switch (p->op) {
    case WEIR_DEV_RECV:
    case WEIR_DEV_SEND:
    case WEIR_DEV_READ_AT:
    case WEIR_DEV_WRITE_AT:
    case WEIR_DEV_ACCEPT:
    case WEIR_DEV_POLL:
    case WEIR_DEV_SHUTDOWN:
    case WEIR_DEV_SOCKNAME:
    case WEIR_DEV_SEND_TO:
    case WEIR_DEV_RECV_FROM:
    case WEIR_DEV_SET_OPTION:
    case WEIR_DEV_GET_OPTION:
    case WEIR_DEV_SIZE:
    case WEIR_DEV_SET_SIZE:
    case WEIR_DEV_LOCK:
    case WEIR_DEV_SYNC:
    case WEIR_DEV_LIST:
    case WEIR_DEV_FSTAT: {
        const WeirDesc *d = desc_of(pending_fd(p));
        return d->kind == DESC_SEARCH || (d->kind == DESC_FILE && !d->read && !d->write);
    }
    default:
        return 0;
    }
}

// FIND_PROGRAM: `name` in the simulated system's own directory of programs, `bin` at the tree's root.
static int sim_find_program(int64_t fd, const uint8_t *name, size_t n, int64_t *v) {
    if (desc_of(fd)->kind != DESC_SEARCH || n == 0 || memchr(name, '/', n) || memchr(name, 0, n) ||
        (name[0] == '.' && (n == 1 || (n == 2 && name[1] == '.'))))
        return EINVAL;
    WeirBytes path = {0};
    bytes_append(&path, (const uint8_t *)"bin/", 4);
    bytes_append(&path, name, n);
    int64_t node;
    int err = sim_walk(fs_root(), path.p, path.len, &node);
    bytes_free(&path);
    if (err) return err;
    if (fs_nodes[node].kind != SIM_FILE || !(fs_nodes[node].mode & 0111)) return EACCES;
    fs_nodes[node].opens++;
    *v = desc_file(node, 0);
    return 0;
}

static int sim_spawn(int64_t prog, int64_t cwd, const uint8_t *b, size_t len, int64_t *v) {
    static const char magic[] = "#!sim\n";
    if (len < WEIR_DEV_SPEC_HEAD || (b[0] & ~WEIR_DEV_SPAWN_GROUP) || b[1] > WEIR_DEV_STREAM_BYTES ||
        b[2] > WEIR_DEV_STREAM_PIPE || (b[3] > WEIR_DEV_STREAM_PIPE && b[3] != WEIR_DEV_STREAM_OUTPUT) ||
        sim_u32(b + 4) == 0)
        return EINVAL;
    SimProc c = {.trapped = INT64_MAX, .left = INT64_MAX, .end = INT64_MAX, .at = sim_clock};
    size_t at = WEIR_DEV_SPEC_HEAD, pos = 0;
    int err = !sim_strings(b, len, &at, sim_u32(b + 4), &c.args) ||
                      !sim_strings(b, len, &at, sim_u32(b + 8), &c.vars) ||
                      (b[1] != WEIR_DEV_STREAM_BYTES && at != len)
                  ? EINVAL
                  : 0;
    const WeirDesc *f = desc_of(prog);
    if (!err && desc_of(cwd)->kind != DESC_DIR) err = ENOTDIR;
    if (!err && (f->kind != DESC_FILE || !(fs_nodes[f->node].mode & 0111))) err = EACCES;
    if (!err) {
        const WeirBytes *x = &fs_nodes[f->node].data;
        size_t n = sizeof magic - 1;
        if (x->len < n || memcmp(x->p, magic, n) != 0) {
            err = ENOEXEC;
        } else {
            bytes_append(&c.text, x->p + n, x->len - n);
            SimStep s;
            int r;
            while ((r = sim_step(&c.text, &pos, &s)) == 1) {}
            if (r < 0) err = ENOEXEC;
        }
    }
    if (err) {
        bytes_free(&c.text);
        bytes_free(&c.args);
        bytes_free(&c.vars);
        return err;
    }
    for (int i = 0; i < 3; i++) c.held[i] = b[1 + i] == WEIR_DEV_STREAM_PIPE;
    for (int i = 0; i < 2; i++) c.read[i] = c.held[i + 1];
    c.errors = b[3] != WEIR_DEV_STREAM_OUTPUT;
    c.fed = !c.held[0];
    c.group = b[0] & WEIR_DEV_SPAWN_GROUP;
    bytes_append(&c.input, b + at, len - at);
    proc_run(&c);
    if (nprocs == procs_cap) {
        procs_cap = procs_cap ? procs_cap * 2 : 4;
        procs = (SimProc *)raw_grow(procs, (size_t)procs_cap, sizeof(SimProc));
    }
    procs[nprocs] = c;
    *v = desc_new(DESC_CHILD);
    desc_of(*v)->proc = nprocs++;
    sim_children = 1;
    return 0;
}

static int sim_child_pipe(int64_t fd, int64_t stream, int64_t *v) {
    const WeirDesc *d = desc_of(fd);
    if (d->kind != DESC_CHILD || stream < 0 || stream > 2 || !procs[d->proc].held[stream]) return EINVAL;
    int64_t c = d->proc;
    procs[c].held[stream] = 0;
    *v = desc_new(DESC_PIPE);
    desc_of(*v)->proc = c;
    desc_of(*v)->stream = (int)stream;
    return 0;
}

// SIGNALS: none comes but by a KILL of the descriptor.
static int sim_signals(int64_t set, int64_t *v) {
    if (!weir_dev_signal_set(set)) return EINVAL;
    for (int64_t i = 0; i < ndescs; i++) {
        if (descs[i].kind == DESC_SIGNALS && (descs[i].signals & (uint32_t)set)) return EBUSY;
    }
    *v = desc_new(DESC_SIGNALS);
    descs[*v - 3].signals = (uint32_t)set;
    return 0;
}

static int sim_kill(int64_t fd, int64_t sig) {
    WeirDesc *d = desc_of(fd);
    if (d->kind == DESC_SIGNALS) {
        if (sig < 1 || sig > WEIR_DEV_SIGNAL_LAST || !(d->signals >> sig & 1)) return EINVAL;
        d->came |= UINT32_C(1) << sig;
        return 0;
    }
    if (d->kind != DESC_CHILD || sig < 1 || sig > 64) return EINVAL;
    if (procs[d->proc].end <= sim_clock) return ESRCH;
    proc_signal(&procs[d->proc], sig);
    return 0;
}

// RECV from child or pipe `d`, once there is something.
static int sim_child_recv(const WeirDesc *d, uint8_t *b, size_t len, int64_t *v) {
    SimProc *c = &procs[d->proc];
    if (d->kind == DESC_PIPE) {
        if (d->stream == 0) return EBADF;
        size_t n = proc_there(c, d->stream - 1, len);
        proc_take(c, d->stream - 1, b, n);
        *v = (int64_t)n;
        return 0;
    }
    if (len < WEIR_DEV_CHILD_RECORD) return EINVAL;
    for (int i = 0; i < 2; i++) {
        int k = i ? 1 - c->turn : c->turn;
        if (!c->held[k + 1] || proc_from(c, k) > sim_clock) continue;
        c->turn = 1 - k;
        size_t n = proc_there(c, k, len - 1);
        b[0] = (uint8_t)(k + 1);
        proc_take(c, k, b + 1, n);
        *v = (int64_t)n + 1;
        return 0;
    }
    b[0] = 0;
    weir_dev_put_le(b, 1, 2, (uint64_t)c->status);
    *v = WEIR_DEV_CHILD_RECORD;
    return 0;
}

static int sim_child_send(const WeirDesc *d, const uint8_t *b, size_t len) {
    SimProc *c = &procs[d->proc];
    if (d->kind == DESC_CHILD) return ENOTSOCK;
    if (d->stream != 0) return EBADF;
    if (len == 0) return 0;
    if (c->end <= sim_clock) return EPIPE;
    proc_feed(c, b, len);
    return 0;
}

// The descriptor of child or pipe `d` closes: the child ends, or its input does.
static void sim_child_close(const WeirDesc *d) {
    SimProc *c = &procs[d->proc];
    if (d->kind == DESC_PIPE) {
        if (d->stream == 0) proc_feed(c, NULL, 0);
        else c->read[d->stream - 1] = 0, c->nwhen[d->stream - 1] = c->out[d->stream - 1].len = 0;
        return;
    }
    if (c->group) c->left = INT64_MAX;
    proc_signal(c, SIGKILL);
}

void weir_rt_sim_close(int64_t fd) {
    WeirDesc *d = desc_of(fd);
    int64_t kind = d->kind;
    desc_drop(d);
    if (kind == DESC_CONN) {
        bytes_free(&d->data);
        WeirDesc *peer = desc_open(d->peer);
        if (peer && peer->kind == DESC_CONN) peer->peer_closed = 1;
    } else if (kind == DESC_CHILD || kind == DESC_PIPE) {
        d->kind = kind;
        sim_child_close(d);
        d->kind = DESC_CLOSED;
    } else if (kind == DESC_LISTENER) {
        while (d->npend > 0) weir_rt_sim_close(backlog_pop(d));
    } else if (kind == DESC_UDP) {
        for (int64_t i = 0; i < d->ngrams; i++) bytes_free(&d->grams[i].data);
        free(d->grams);
        d->grams = NULL;
    } else if (kind == DESC_FILE) {
        SimNode *x = &fs_nodes[d->node];
        // A close of a file written through since its last sync syncs it first (decision 4508).
        if (d->dirty && !d->unsynced) fs_synced(x);
        x->opens--;
        bytes_free(&d->snap);
        fs_reclaim(d->node);
    }
}

const uint8_t *weir_rt_sim_map(int64_t fd, uint64_t *len) {
    static const uint8_t none[1];
    const WeirDesc *d = desc_open(fd);
    *len = d ? (uint64_t)d->snap.len : 0;
    return *len ? d->snap.p : none;
}
#endif

// `map_bytes(f)` (R-Path clause 6): the snapshot MAP descriptor `*f` holds, its length in
// `*len`; the empty view for any other descriptor. A simulated one carries SIM_MAP_TAG; its
// snapshot stays where it is until its close, which no view outlives (R-Loan), so only the
// lookup takes the lock.
const uint8_t *weir_rt_map_bytes(const int64_t *f, uint64_t *len) {
    static const uint8_t none[1];
    int64_t fd = *f;
    if (fd & SIM_MAP_TAG) {
        rt_enter();
        const uint8_t *p = weir_rt_sim_map(fd, len);
        rt_leave();
        return p;
    }
    if (dev_real) return weir_dev_map_bytes(fd, len);
    *len = 0;
    return none;
}

#if !defined(WEIR_RT_SIM)
// Whether a recv from connection `c` is answered now (the interpreter's `Conn`): it has bytes, or a
// read past them answers at once.
static int sim_receives(const WeirDesc *c) {
    return c->data.len > 0 || c->peer_closed || c->peer_done || c->shut_read || c->reset;
}

// Whether an operand of `p` is outside its op's domain, on every device alike: 0 or the errno.
static int sim_operand_err(const WeirPending *p) {
    return weir_dev_operand_err(p->op, p->x, p->y, p->b, (uint64_t)p->len, p->b2, (uint64_t)p->len2);
}

// Which of the events `mask` descriptor `d` has now, or an error or a hang-up, which a poll answers
// unasked (the interpreter's `polled`; Linux's `tcp_poll` and `inet_csk_listen_poll`): nothing here
// is ever full, so a connection always takes output.
static int64_t sim_polled(const WeirDesc *d, int64_t mask) {
    int64_t has = WEIR_DEV_POLLIN | WEIR_DEV_POLLOUT;
    if (d->kind == DESC_CHILD || d->kind == DESC_PIPE) {
        int fed = d->kind == DESC_PIPE && d->stream == 0;
        has = fed ? WEIR_DEV_POLLOUT : child_comes(d, INT64_MAX) <= sim_clock ? WEIR_DEV_POLLIN : 0;
    } else if (d->kind == DESC_LISTENER) {
        has = d->stopped ? WEIR_DEV_POLLOUT | WEIR_DEV_POLLHUP : d->npend > 0 ? WEIR_DEV_POLLIN : 0;
    } else if (d->kind == DESC_CONN) {
        int ended = d->reset || (d->shut_write && (d->shut_read || d->peer_closed || d->peer_done));
        has = WEIR_DEV_POLLOUT | (sim_receives(d) ? WEIR_DEV_POLLIN : 0) |
              (ended ? WEIR_DEV_POLLHUP : 0) | (d->err ? WEIR_DEV_POLLERR : 0);
    } else if (d->kind == DESC_UDP) {
        has = WEIR_DEV_POLLOUT | (d->ngrams ? WEIR_DEV_POLLIN : 0);
    } else if (d->kind == DESC_SIGNALS) {
        has = d->came ? WEIR_DEV_POLLIN : 0;
    }
    return has & (mask | WEIR_DEV_POLL_UNASKED);
}

__attribute__((noinline)) static int sim_poll_enabled(const WeirPending *p) {
    const WeirDesc *d = desc_open(pending_fd(p));
    return !d || sim_operand_err(p) || sim_polled(d, p->x);
}

// Of a recv `p` from `c`, no connection.
__attribute__((noinline)) static int sim_other_enabled(const WeirPending *p, const WeirDesc *c) {
    if (c->kind == DESC_CHILD || (c->kind == DESC_PIPE && c->stream != 0)) return child_comes(c, p->x) <= sim_clock;
    return c->kind != DESC_SIGNALS || c->came || p->len == 0;
}

// Whether `p` completes now, its deadline aside (the interpreter's `enabled_on`): an accept needs a
// queued server half, a recv inbox bytes or a closed peer, a poll an event it asks for, and any
// other op is enabled. An fd naming no open descriptor counts as enabled, so its completion is the
// ill case, and so does an operand the device refuses.
uint8_t weir_rt_sim_enabled(const WeirPending *p) {
    // Apart from the rest, which every scan of what is in flight asks: these call others.
    if (p->op == WEIR_DEV_POLL) return sim_poll_enabled(p);
    switch (p->op) {
    case WEIR_DEV_ACCEPT: {
        const WeirDesc *l = desc_open(pending_fd(p));
        return !l || l->kind != DESC_LISTENER || l->npend > 0 || l->stopped;
    }
    case WEIR_DEV_RECV: {
        const WeirDesc *c = desc_open(pending_fd(p));
        return !c || (c->kind == DESC_CONN ? sim_receives(c) : sim_other_enabled(p, c));
    }
    case WEIR_DEV_RECV_FROM: {
        const WeirDesc *s = desc_open(pending_fd(p));
        return !s || s->kind != DESC_UDP || s->ngrams > 0 || sim_operand_err(p);
    }
    default:
        return 1;
    }
}

static WeirCompletion res_ok(int64_t v) {
    return (WeirCompletion){.tag = 0, .val = v};
}

static WeirCompletion res_err(int64_t e) {
    return (WeirCompletion){.tag = 1, .val = weir_errno(e)};
}

// A file op's completion: its result `v`, or `err`.
static WeirCompletion res_of(int err, int64_t v) {
    return err ? res_err(err) : res_ok(v);
}

// Queues the `len` bytes at `b`, sent from `from`, at place `at` of UDP socket `d`'s datagrams.
static void datagram_put(WeirDesc *d, int64_t at, const WeirDevAddr *from, const void *b, size_t len) {
    if (d->ngrams == d->gramcap) {
        d->gramcap = d->gramcap ? d->gramcap * 2 : 8;
        d->grams = (WeirDatagram *)raw_grow(d->grams, (size_t)d->gramcap, sizeof(WeirDatagram));
    }
    memmove(d->grams + at + 1, d->grams + at, (size_t)(d->ngrams - at) * sizeof(WeirDatagram));
    d->ngrams++;
    d->grams[at] = (WeirDatagram){.from = *from};
    bytes_grow(&d->grams[at].data, len);
    if (len) memcpy(d->grams[at].data.p, b, len);
}

// Why `d`, no UDP socket, sends and receives no datagram.
static int not_udp(const WeirDesc *d) {
    return d->kind == DESC_LISTENER || d->kind == DESC_CONN ? EINVAL : ENOTSOCK;
}

// SEND_TO: the datagram joins the queue of the UDP socket its address reaches, or nobody's: it is
// sent all the same. `slot_short_at` misplaces it by its draw `r` (R-Device clause 12), `p->y` then
// `1 + r mod 3`: 1 lost, 2 twice, 3 held back, behind the next that comes.
static WeirCompletion sim_send_to(const WeirPending *p) {
    const WeirDesc *d = desc_of(pending_fd(p));
    if (d->kind != DESC_UDP) return res_err(not_udp(d));
    WeirDevAddr to, from = d->addr;
    weir_dev_addr_read(p->b2, (uint64_t)p->len2, &to);
    if (to.family != from.family) return res_err(EAFNOSUPPORT);
    // The most a packet of the family has room for.
    if (p->len > (to.family == WEIR_DEV_ADDR_IPV6 ? 65527 : 65507)) return res_err(EMSGSIZE);
    static const uint8_t all[4] = {255, 255, 255, 255};
    if (to.family == WEIR_DEV_ADDR_IPV4 && !memcmp(to.ip, all, 4) &&
        !d->options[WEIR_DEV_OPTION_BROADCAST])
        return res_err(EACCES);
    if (weir_dev_addr_any(&from)) from = weir_dev_addr_loopback(from.family, from.port);
    to = addr_reached(to);
    int64_t at = socket_serving(&to, DESC_UDP);
    if (at && p->y != 1) {
        WeirDesc *q = &descs[at - 3];
        q->reached++;
        if (p->y == 3) {
            datagram_put(q, q->ngrams, &from, p->b, (size_t)p->len);
            q->nheld++;
        } else {
            datagram_put(q, q->ngrams - q->nheld, &from, p->b, (size_t)p->len);
            if (p->y == 2) datagram_put(q, q->ngrams - q->nheld, &from, p->b, (size_t)p->len);
            q->nheld = 0; // now queued behind it
        }
    }
    return res_ok(p->len);
}

// RECV_FROM: the oldest datagram, what the buffer takes of it, and its sender's record; its own
// length.
static WeirCompletion sim_recv_from(const WeirPending *p) {
    WeirDesc *d = desc_of(pending_fd(p));
    if (d->kind != DESC_UDP) return res_err(not_udp(d));
    WeirDatagram g = d->grams[0];
    d->ngrams--;
    if (d->nheld > d->ngrams) d->nheld = d->ngrams;
    memmove(d->grams, d->grams + 1, (size_t)d->ngrams * sizeof(WeirDatagram));
    size_t n = g.data.len < (size_t)p->len ? g.data.len : (size_t)p->len;
    if (n) memcpy((void *)p->b, g.data.p, n);
    weir_dev_addr_write((void *)p->b2, (uint64_t)p->len2, &g.from);
    int64_t whole = (int64_t)g.data.len;
    bytes_free(&g.data);
    return res_ok(whole);
}

// Whether `a` is an IPv6 address that stands for an IPv4 one, which no socket of IPv6 alone is bound to.
static int addr_mapped(const WeirDevAddr *a) {
    static const uint8_t mapped[12] = {[10] = 0xff, [11] = 0xff};
    return a->family == WEIR_DEV_ADDR_IPV6 && !memcmp(a->ip, mapped, sizeof mapped);
}

// The completion of `p`, which `weir_rt_sim_enabled` admits: the interpreter's `device_io` without
// faults. Counts are full: a recv or send moves all it can, a file access its whole range. An
// operand outside the device's domain (`weir_dev_operand_err`) fails EINVAL, as on the real
// backends.
static WeirCompletion device_complete(const WeirPending *p) {
    int bad = sim_operand_err(p);
    if (bad) return res_err(bad);
    int64_t v = 0;
    if (sim_opaque(p)) return res_err(EBADF);
    switch (p->op) {
    case WEIR_DEV_CLOSE:
        // The simulated tree loses nothing on its way to the device: every close is `Ok`.
        weir_rt_sim_close(p->x);
        return res_ok(0);
    case WEIR_DEV_TIMEOUT:
        // Its caller moves the clock to its deadline (`sim_clock_to`).
        return res_ok(0);
    case WEIR_DEV_LISTEN: {
        WeirDevAddr addr;
        weir_dev_addr_read(p->b, (uint64_t)p->len, &addr);
        if (!addr.port && !(addr.port = sim_free_port(0))) return res_err(EADDRINUSE);
        int shares = (int)(p->y & WEIR_DEV_SHARE_PORT);
        if (addr_mapped(&addr)) return res_err(EINVAL);
        if (listener_beside(&addr, shares)) return res_err(EADDRINUSE);
        int64_t fd = desc_new(DESC_LISTENER);
        desc_of(fd)->addr = addr;
        desc_of(fd)->backlog = p->x;
        desc_of(fd)->shares = shares;
        return res_ok(fd);
    }
    case WEIR_DEV_BIND: {
        WeirDevAddr addr;
        weir_dev_addr_read(p->b, (uint64_t)p->len, &addr);
        if (!addr.port && !(addr.port = sim_free_port(1))) return res_err(EADDRINUSE);
        int shares = (int)(p->x & WEIR_DEV_SHARE_PORT);
        if (addr_mapped(&addr)) return res_err(EINVAL);
        if (udp_beside(&addr, shares)) return res_err(EADDRINUSE);
        int64_t fd = desc_new(DESC_UDP);
        desc_of(fd)->addr = addr;
        desc_of(fd)->shares = shares;
        return res_ok(fd);
    }
    case WEIR_DEV_SEND_TO:
        return sim_send_to(p);
    case WEIR_DEV_RECV_FROM:
        return sim_recv_from(p);
    case WEIR_DEV_CONNECT: {
        WeirDevAddr to;
        weir_dev_addr_read(p->b, (uint64_t)p->len, &to);
        to = addr_reached(to);
        int64_t lfd = socket_serving(&to, DESC_LISTENER);
        if (!lfd || descs[lfd - 3].npend >= descs[lfd - 3].backlog) return res_err(ECONNREFUSED);
        uint16_t port = sim_free_port(0);
        if (!port) return res_err(EADDRNOTAVAIL);
        // Each end's own address: the client's a fresh port on loopback, the server's the address
        // it was reached at.
        int64_t c = desc_new(DESC_CONN);
        int64_t s = desc_new(DESC_CONN);
        descs[c - 3].peer = s;
        descs[s - 3].peer = c;
        descs[c - 3].addr = weir_dev_addr_loopback(to.family, port);
        descs[c - 3].dialed = 1;
        descs[s - 3].addr = to;
        memcpy(descs[s - 3].options, descs[lfd - 3].options, sizeof descs[s - 3].options);
        backlog_push(&descs[lfd - 3], s);
        descs[lfd - 3].reached++;
        descs[s - 3].label = descs[lfd - 3].label;
        return res_ok(c);
    }
    case WEIR_DEV_CWD:
        return res_ok(desc_dir(fs_root()));
    case WEIR_DEV_PREOPEN:
        // The simulated world is handed no directory but its root (R-Path clause 3).
        return res_err(EACCES);
    case WEIR_DEV_OPENAT: {
        int err = sim_open(p, &v);
        return res_of(err, v);
    }
    case WEIR_DEV_MKDIRAT:
    case WEIR_DEV_REMOVEAT:
        return res_of(sim_entry(p), 0);
    case WEIR_DEV_RENAMEAT:
        return res_of(sim_rename(p), 0);
    case WEIR_DEV_LINKAT:
        return res_of(sim_link(p), 0);
    case WEIR_DEV_SET_SIZE:
        return res_of(sim_set_size(p), 0);
    case WEIR_DEV_LOCK:
        return res_of(sim_lock(p), 0);
    case WEIR_DEV_SIZE: {
        const WeirDesc *d = desc_of(pending_fd(p));
        if (d->kind == DESC_FILE) return res_ok((int64_t)fs_nodes[d->node].data.len);
        return res_err(d->kind == DESC_DIR ? EISDIR : ESPIPE);
    }
    case WEIR_DEV_SYNC: {
        // A file's unsynced writes become durable; a directory's unsynced name changes do, with
        // those they depend on (`fs_names_synced`); a socket is EINVAL, as fdatasync answers.
        WeirDesc *d = desc_of(pending_fd(p));
        // A descriptor owing a failed sync's error reports it, once, and nothing else is done.
        if ((d->kind == DESC_FILE || d->kind == DESC_DIR) && d->failed) {
            d->failed = 0;
            fs_nodes[d->node].failed = 0;
            return res_err(EIO);
        }
        if (d->kind == DESC_FILE) {
            fs_synced(&fs_nodes[d->node]);
            d->dirty = 0;
        }
        if (d->kind == DESC_DIR) fs_names_synced(d->node);
        return d->kind == DESC_FILE || d->kind == DESC_DIR ? res_ok(0) : res_err(EINVAL);
    }
    case WEIR_DEV_LIST: {
        int err = sim_list(p, &v);
        return res_of(err, v);
    }
    case WEIR_DEV_STATAT:
        return res_of(sim_statat(p), WEIR_DEV_STAT_LEN);
    case WEIR_DEV_FSTAT: {
        // A socket has no node: no inode, size or times (the interpreter's `Stat::socket`).
        const WeirDesc *d = desc_of(pending_fd(p));
        if ((uint64_t)p->len < WEIR_DEV_STAT_LEN) return res_err(ERANGE);
        if (d->kind == DESC_FILE || d->kind == DESC_DIR) {
            sim_record(d->node, (uint8_t *)p->b);
        } else {
            const int64_t none[4] = {0, 0, 0, 0};
            sim_put_record((uint8_t *)p->b, SIM_SOCKET_MODE, 1, 0, 0, none);
        }
        return res_ok(WEIR_DEV_STAT_LEN);
    }
    case WEIR_DEV_READLINKAT: {
        int err = sim_readlink(p, &v);
        return res_of(err, v);
    }
    case WEIR_DEV_RESOLVE: {
        // The network's one host is the program's, `localhost`.
        WeirDevAddr all[2] = {{0}};
        int n = weir_dev_numeric((const char *)p->b, (uint64_t)p->len, &all[0]);
        if (n < 0) return res_err(-n);
        if (n == 0) {
            n = weir_dev_localhost((const char *)p->b, (uint64_t)p->len, all);
            if (n == 0) return res_err(ENOENT);
        }
        return res_of(weir_dev_addrs_write((void *)p->b2, (uint64_t)p->len2, all, n), n);
    }
    case WEIR_DEV_SYMLINKAT:
        return res_of(sim_symlink(p), 0);
    case WEIR_DEV_ACCEPT: {
        WeirDesc *l = desc_of(pending_fd(p));
        if (l->kind != DESC_LISTENER || l->stopped) return res_err(EINVAL);
        if (l->npend == 0) rt_halt("an accept with no pending connection completed");
        return res_ok(backlog_pop(l));
    }
    case WEIR_DEV_RECV: {
        WeirDesc *c = desc_of(pending_fd(p));
        if (c->kind == DESC_CHILD || c->kind == DESC_PIPE) {
            int err = sim_child_recv(c, (uint8_t *)p->b, (size_t)p->len, &v);
            return res_of(err, v);
        }
        if (c->kind == DESC_SIGNALS) {
            int64_t n = weir_dev_signal_take(&c->came, (uint8_t *)p->b, (uint64_t)p->len);
            return n ? res_ok(n) : res_err(EINVAL);
        }
        if (c->kind != DESC_CONN) return res_err(EINVAL);
        if (c->data.len == 0 && c->err) {
            int e = c->err;
            c->err = 0;
            return res_err(e);
        }
        size_t n = c->data.len < (size_t)p->len ? c->data.len : (size_t)p->len;
        if (n > 0) memcpy(p->b, c->data.p, n);
        bytes_drop(&c->data, n);
        return res_ok((int64_t)n);
    }
    case WEIR_DEV_SEND: {
        WeirDesc *c = desc_of(pending_fd(p));
        if (c->kind == DESC_CHILD || c->kind == DESC_PIPE)
            return res_of(sim_child_send(c, (const uint8_t *)p->b, (size_t)p->len), p->len);
        if (c->kind == DESC_SIGNALS) return res_err(ENOTSOCK);
        if (c->kind != DESC_CONN) return res_err(EINVAL);
        if (c->peer_closed || c->shut_write || c->reset) return res_err(EPIPE);
        WeirDesc *q = &descs[c->peer - 3];
        if (q->shut_read && q->shut_write && p->len > 0) {
            // Data reaching an end shut both ways resets the connection (Linux's RST).
            q->reset = c->reset = 1;
            q->err = ECONNRESET;
            return res_ok(p->len);
        }
        bytes_append(&q->data, p->b, (size_t)p->len);
        return res_ok(p->len);
    }
    case WEIR_DEV_SHUTDOWN: {
        // `how` 0 read, 1 write, 2 both (`weir_dev_operand_err`): shutdown(2) as Linux answers.
        WeirDesc *c = desc_of(pending_fd(p));
        if (c->kind == DESC_LISTENER) {
            if (c->stopped) return res_err(ENOTCONN);
            if (p->x != 1) {
                // A read shutdown stops a listener: its queued connections close, a connect is
                // refused and an accept EINVAL.
                c->stopped = 1;
                while (c->npend > 0) weir_rt_sim_close(backlog_pop(c));
            }
            return res_ok(0);
        }
        if (c->kind == DESC_UDP) return res_err(ENOTCONN);
        if (c->kind != DESC_CONN) return res_err(ENOTSOCK);
        if (conn_gone(c)) return res_err(ENOTCONN);
        if (p->x != 1) c->shut_read = 1;
        if (p->x != 0 && !c->shut_write) {
            c->shut_write = 1;
            WeirDesc *q = desc_open(c->peer);
            if (q && q->kind == DESC_CONN) q->peer_done = 1;
        }
        return res_ok(0);
    }
    case WEIR_DEV_SET_OPTION:
    case WEIR_DEV_GET_OPTION: {
        WeirDesc *c = desc_of(pending_fd(p));
        if (c->kind != DESC_LISTENER && c->kind != DESC_CONN && c->kind != DESC_UDP) return res_err(ENOTSOCK);
        if (!weir_dev_option_has(p->x, c->kind == DESC_UDP)) return res_err(EOPNOTSUPP);
        if (p->op == WEIR_DEV_GET_OPTION) return res_ok(c->options[p->x]);
        c->options[p->x] = p->y;
        return res_ok(0);
    }
    case WEIR_DEV_SOCKNAME: {
        // `peer` 0 or 1 (`weir_dev_operand_err`); the peer's address once the connection is gone,
        // or a listener's, is ENOTCONN, as getpeername(2) answers.
        const WeirDesc *c = desc_of(pending_fd(p));
        if (c->kind != DESC_LISTENER && c->kind != DESC_CONN && c->kind != DESC_UDP) return res_err(ENOTSOCK);
        if (p->x && (c->kind != DESC_CONN || conn_gone(c))) return res_err(ENOTCONN);
        const WeirDevAddr *a = p->x ? &descs[c->peer - 3].addr : &c->addr;
        return res_of(weir_dev_addr_write((void *)p->b, (uint64_t)p->len, a), (int64_t)weir_dev_addr_len(a));
    }
    case WEIR_DEV_READ_AT: {
        // As pread: the access (`sim_positional_err`), then an end past INT64_MAX is EINVAL.
        const WeirDesc *f = desc_of(pending_fd(p));
        int err = sim_positional_err(f, 0);
        if (err) return res_err(err);
        size_t off = (size_t)p->x;
        if ((uint64_t)p->len > INT64_MAX - off) return res_err(EINVAL);
        const WeirBytes *b = &fs_nodes[f->node].data;
        size_t n = 0;
        if (off < b->len) {
            n = b->len - off;
            if (n > (size_t)p->len) n = (size_t)p->len;
        }
        if (n > 0) memcpy(p->b, b->p + off, n);
        return res_ok((int64_t)n);
    }
    case WEIR_DEV_WRITE_AT: {
        // As pwrite: the access, then an end past INT64_MAX is EINVAL, whatever the length.
        WeirDesc *f = desc_of(pending_fd(p));
        int err = sim_positional_err(f, 1);
        if (err) return res_err(err);
        uint64_t off = (uint64_t)p->x;
        if ((uint64_t)p->len > INT64_MAX - off) return res_err(EINVAL);
        if (f->append) off = fs_nodes[f->node].data.len;
        // As the interpreter's simulator (`MAX_FILE_BYTES`): a file grown past 2^24 bytes ends
        // the run inconclusive, the machine's memory and not the program's meaning ending it.
        if (p->len > 0 && off + (uint64_t)p->len > SIM_MAX_FILE_BYTES) {
            exit_inconclusive("memory limit exhausted");
        }
        if (p->len > 0) {
            SimNode *x = &fs_nodes[f->node];
            fs_record(x, off, p->len);
            f->dirty = 1;
            bytes_grow(&x->data, (size_t)(off + (uint64_t)p->len));
            memcpy(x->data.p + off, p->b, (size_t)p->len);
            fs_stamp(f->node);
        }
        return res_ok(p->len);
    }
    case WEIR_DEV_POLL:
        return res_ok(sim_polled(desc_of(pending_fd(p)), p->x));
    case WEIR_DEV_SPAWN: {
        // The directory, its second descriptor, came where a first buffer does.
        int err = sim_spawn(pending_fd(p), *(const int64_t *)p->b, (const uint8_t *)p->b2, (size_t)p->len2, &v);
        return res_of(err, v);
    }
    case WEIR_DEV_SEARCH_PATH:
        return res_ok(desc_new(DESC_SEARCH));
    case WEIR_DEV_SIGNALS: {
        int err = sim_signals(p->x, &v);
        return res_of(err, v);
    }
    case WEIR_DEV_FIND_PROGRAM: {
        int err = sim_find_program(pending_fd(p), (const uint8_t *)p->b, (size_t)p->len, &v);
        return res_of(err, v);
    }
    case WEIR_DEV_CHILD_PIPE: {
        int err = sim_child_pipe(pending_fd(p), p->x, &v);
        return res_of(err, v);
    }
    case WEIR_DEV_KILL:
        return res_of(sim_kill(pending_fd(p), p->x), 0);
    default:
        rt_halt("unknown device op");
    }
}

void weir_rt_sim_complete(const WeirPending *p, int64_t by, WeirCompletion *out) {
    fs_by = by;
    *out = device_complete(p);
    fs_by = 0;
}

// Whether `p`, a RECV_FROM or a poll for reading, is enabled by datagrams held back alone.
uint8_t weir_rt_sim_only_held(const WeirPending *p) {
    if (sim_operand_err(p) || (p->op == WEIR_DEV_POLL && p->x != WEIR_DEV_POLLIN)) return 0;
    const WeirDesc *d = desc_open(pending_fd(p));
    return d && d->kind == DESC_UDP && d->nheld && d->nheld == d->ngrams;
}

int64_t weir_rt_sim_peer_label(const WeirPending *p) {
    if (p->op == WEIR_DEV_RECV || p->op == WEIR_DEV_SEND || p->op == WEIR_DEV_POLL) {
        const WeirDesc *c = desc_open(pending_fd(p));
        const WeirDesc *q = c && c->kind == DESC_CONN && !c->peer_closed ? desc_open(c->peer) : NULL;
        return q ? q->label : -1;
    }
    if (p->op == WEIR_DEV_CONNECT && !sim_operand_err(p)) {
        WeirDevAddr to;
        weir_dev_addr_read(p->b, (uint64_t)p->len, &to);
        to = addr_reached(to);
        int64_t lfd = socket_serving(&to, DESC_LISTENER);
        if (lfd) return descs[lfd - 3].label;
    }
    if (p->op == WEIR_DEV_SEND_TO && !sim_operand_err(p)) {
        WeirDevAddr to;
        weir_dev_addr_read(p->b2, (uint64_t)p->len2, &to);
        to = addr_reached(to);
        int64_t fd = socket_serving(&to, DESC_UDP);
        if (fd) return descs[fd - 3].label;
    }
    return -1;
}
#endif

// Whether `op` is a timer: a listed simulated one keeps its deadline on the device clock, its
// submit's clock plus its delay, in `pend.y`, as one that reached no worker keeps its real one.
static int dev_timer(int64_t op) {
    return op == WEIR_DEV_TIMEOUT || op == WEIR_DEV_PARK_TIMEOUT;
}

#if !defined(WEIR_RT_SCHED)

// Moves a submitted slot of generation `gen` to INFLIGHT, publishing its fields; a wake meanwhile
// moved EMPTY to NOTIFIED, whose notification is dropped as well, but for a timed park, which it
// wakes (as `slot_park` keeps one; decision 11509 (b)).
static void slot_publish(WeirSlot *s, int64_t gen, int64_t from) {
    while (!slot_cas(s, gen, from, SLOT_INFLIGHT)) {
        int64_t tag = slot_tag(s);
        if (tag_gen(tag) != gen || tag_state(tag) != SLOT_NOTIFIED) rt_halt("submit with a stale waker");
        from = SLOT_NOTIFIED;
        s->woken = s->pend.op == WEIR_DEV_PARK_TIMEOUT;
    }
}

// Under the runtime lock, after a listed entry is submitted or an entry that reached no worker is
// completed with the result it holds: neither touches the device, so only a reaper can be let go,
// or on the simulated device one in `slot_next`, which completes it (`next_land`).
// On a real backend a reaper in `block_on` waits for `reaped` to move, whichever thread completed
// the entry, so it is woken here as a worker's batch wakes it (`dev_apply_batch`). A reaper woken
// only while the entry completes now (`listed_ready`) slept on when another thread took it first,
// and with nothing left in flight nothing woke it again (decision 3710). A simulated completion
// wakes the registry itself (`inflight_complete`).
static void listed_wake(void) {
    if (!dev_real || __atomic_load_n(&reap_waiters, __ATOMIC_SEQ_CST) > 0) rt_wake();
}

// A sleep or timed park submitted by a task whose group was cancelled before it: ended here as the
// cancel would end it in flight, with no device, so that a thread that only ends a wait makes none.
// 0, and nothing done, for a timed park whose key was woken, which answers `true`.
static int timer_undone(WeirSlotsRt *rt, WeirSlot *s, int64_t i, int64_t gen, WeirFrame *k,
                        const WeirPending *p) {
    int parks = p->op == WEIR_DEV_PARK_TIMEOUT;
    if (parks && tag_state(slot_tag(s)) == SLOT_NOTIFIED) return 0;
    s->cont = k;
    s->pend = *p;
    s->once = 1;
    s->woken = 0;
    __atomic_store_n(&s->loopback, 0, __ATOMIC_RELEASE);
    s->next_free = 0;
    s->dev_key = -1;
    __atomic_store_n(&s->dev_worker, -1, __ATOMIC_RELEASE);
    s->done = (WeirCompletion){0, 0, 1};
    if (!slot_cas(s, gen, SLOT_EMPTY, SLOT_DONE) && (parks || !slot_cas(s, gen, SLOT_NOTIFIED, SLOT_DONE))) return 0;
    ready_push(rt, k, (int32_t)(i + 1));
    return 1;
}

// On the real backend a thread with a worker submits without the runtime lock: the device tables
// are its own (cancels from other threads queue on its list, under its lock), and its completion
// is applied by its own pump. The simulator, a `Loopback` submit on any backend, and an op that
// reached no worker keep the in-flight list, under the runtime lock. `dev_worker` is atomic: a
// canceller reads it before it knows the slot is still this submission's (`dev_cancel_slot`).
void weir_rt_slot_submit(WeirSlots *t, const WeirWaker *w, WeirFrame *k, int64_t op, void *a,
                         void *b, int64_t len, void *b2, int64_t len2, int64_t x, int64_t y,
                         int64_t once, int64_t loopback) {
    WeirPending p = {op, a, b, len, b2, len2, x, y};
    if (dev_real) fd_sync_seen(&p);
    WeirSlotsRt *rt = rt_of(t);
    int64_t i = slot_key(rt, w);
    if (i < 0) rt_halt("submit with a stale waker");
    WeirSlot *s = slot_at(rt, i);
    label_in(rt, k);
    int64_t gw = __atomic_load_n(&s->group, __ATOMIC_RELAXED);
    int64_t tag = slot_tag(s), from = tag_state(tag);
    // A `Notified` slot's notification is dropped, but a timed park keeps it: it starts woken. A
    // parked or used slot is a stale waker.
    if (tag_gen(tag) != w->gen || (from != SLOT_EMPTY && from != SLOT_NOTIFIED)) {
        rt_halt("submit with a stale waker");
    }
    if (dev_real && !loopback && once && dev_timer(op) && group_cancel_seen(rt, gw) &&
        timer_undone(rt, s, i, w->gen, k, &p)) {
        return;
    }
    s->cont = k;
    s->pend = p;
    s->once = once;
    // Atomic: `group_cancel_seen` may read it, of a group whose slot this was.
    __atomic_store_n(&s->cancel, 0, __ATOMIC_RELAXED);
    s->woken = op == WEIR_DEV_PARK_TIMEOUT && from == SLOT_NOTIFIED;
    __atomic_store_n(&s->loopback, loopback != 0, __ATOMIC_RELEASE);
    s->next_free = 0;
    s->dev_key = -1; // no key: a cancel finds the result decided
    __atomic_store_n(&s->dev_worker, -1, __ATOMIC_RELEASE);
    int err = 0;
    if (dev_real && !loopback && dev_w < 0) {
        rt_enter();
        err = dev_me();
        rt_leave();
    }
    if (!dev_real || loopback || err) {
        rt_enter();
        // A timer's deadline orders it (`listed_take_first`).
        if (!err && dev_timer(op)) s->pend.y = weir_rt_sim_deadline(x);
        slot_publish(s, w->gen, from);
        __atomic_add_fetch(&rt->inflight, 1, __ATOMIC_SEQ_CST);
        if (err) {
            dev_submit_unattached(rt, i, &p, err);
        } else {
            if (rt->inflight_tail) slot_at(rt, rt->inflight_tail - 1)->next_free = i + 1;
            else __atomic_store_n(&rt->inflight_head, i + 1, __ATOMIC_RELAXED);
            rt->inflight_tail = i + 1;
            timed_last.table = 0;
            if (timed_count.table == rt->id) timed_count.n += slot_timed(s);
            listed_wake(); // a reaper's `listed_ready` may hold now
        }
        rt_leave();
        // A task of a cancelled group submits: its op is asked to cancel, as the cancel asks of
        // one in flight before it (`group_cancel_seen`).
        if (group_cancel_seen(rt, gw)) weir_rt_slot_cancel(t, w);
        return;
    }
    int64_t key = dev_key_new(rt, i, NULL);
    __atomic_store_n(&s->dev_worker, dev_w, __ATOMIC_RELEASE);
    s->dev_key = key;
    slot_publish(s, w->gen, from);
    __atomic_add_fetch(&rt->inflight, 1, __ATOMIC_SEQ_CST);
    if (dev_timer(op)) due_add(rt, i, w->gen, x);
    dev_submit_op(&p, key);
    if (op == WEIR_DEV_PARK_TIMEOUT) {
        // A park woken before its timer was armed completes `true` at once: the timer goes.
        DevWorker *dw = &dev_workers[dev_w];
        pthread_mutex_lock(&dw->lock);
        // Not where another thread completed it since (`timers_take`): the slot may be another op's.
        if (dw->keys[key].rt && s->woken) dev_issue_cancel(dev_w, key);
        pthread_mutex_unlock(&dw->lock);
    }
    if (group_cancel_seen(rt, gw)) weir_rt_slot_cancel(t, w);
}

// The deadline op `p` was given, its last operand (R-Device clause 10), as it is.
static int64_t pending_until(const WeirPending *p) {
    return p->op == WEIR_DEV_POLL ? p->y : p->x;
}

// Whether simulated entry `s` is one of the program's to end by its deadline: a `Loopback` wait that
// has one (the interpreter's `timed_loopback`), which `slot_timed` counts, enabled or not.
static int slot_timed(const WeirSlot *s) {
    return __atomic_load_n(&s->loopback, __ATOMIC_RELAXED) &&
           weir_dev_until(s->pend.op, s->pend.x, s->pend.y) != INT64_MAX;
}

// `slot_due` of an entry whose op, a timer's aside, is not enabled.
__attribute__((noinline)) static int64_t slot_due_unready(const WeirSlot *s) {
    if (dev_timer(s->pend.op)) {
        if (s->woken) return -1;
        return s->once && s->cancel && sim_clock < s->pend.y ? sim_clock : s->pend.y;
    }
    int64_t until = __atomic_load_n(&s->loopback, __ATOMIC_RELAXED)
                        ? INT64_MAX
                        : weir_dev_until(s->pend.op, s->pend.x, s->pend.y);
    int64_t comes = sim_comes(&s->pend);
    if (comes < until) until = comes;
    return until == INT64_MAX || (s->once && s->cancel) ? -1 : until;
}

// The deadline that orders simulated entry `s` on the device clock (the interpreter's
// `deadline_of`): its timer's, or that of a wait for what is not there yet; -1 for an entry due now
// (no timer, a timed park a wake completed, a wait whose op is enabled or its cancel requested) and
// for one that no time completes (a wait with no deadline, or a `Loopback` one's, whose time is the
// program's). A simulated child does what it does next at an instant of its own, on either. A timer
// whose cancel was requested ends by it, now, so no later timer goes before it and moves the clock.
static int64_t slot_due(const WeirSlot *s) {
    int64_t due = slot_due_unready(s);
    return due < 0 || dev_timer(s->pend.op) || !weir_rt_sim_enabled(&s->pend) ? due : -1;
}

// The interpreter's `ready_at`: a `once` op whose cancel was requested completes at once; any
// other op completes when it is enabled, and a timer, or a wait at its deadline, only once no
// sleeper's deadline, `wake` (`sleep_next`, read once per scan), comes before its own, so sleepers
// and timers fall due in one order (decision 11797).
static int slot_completes(const WeirSlot *s, int64_t wake) {
    if (s->once && s->cancel) return 1;
    if (weir_rt_sim_enabled(&s->pend)) return !dev_timer(s->pend.op) || wake < 0 || s->woken || s->pend.y <= wake;
    // Most waits that are looked at are not over and have no deadline.
    if (!sim_children && pending_until(&s->pend) == INT64_MAX) return 0;
    int64_t due = slot_due_unready(s);
    return due >= 0 && (wake < 0 || due <= wake);
}

// A listed entry is the simulator's (every entry on the simulated backend, a `Loopback` one on
// any), or one that reached no worker, whose result waits in `done`.
static inline int listed_sim(const WeirSlot *s) {
    return !dev_real || __atomic_load_n(&s->loopback, __ATOMIC_ACQUIRE);
}

// Whether listed entry `s`, a timer that reached no worker, completes now: once woken, cancelled
// or due (`dev_submit_unattached`).
static int unattached_completes(const WeirSlot *s) {
    return s->woken || (s->once && s->cancel) || weir_dev_now() >= s->pend.y;
}

// Whether listed entry `s` completes now: a simulated one as `slot_completes` says, one that
// reached no worker as `unattached_completes` does. `lb`: only `Loopback` entries count, as the
// `Loopback` built-ins index them; a `Reactor` entry completes in the device's order (R-Device
// clause 11).
static int listed_completes(const WeirSlot *s, int lb, int64_t wake) {
    if (lb && !__atomic_load_n(&s->loopback, __ATOMIC_RELAXED)) return 0;
    return listed_sim(s) ? slot_completes(s, wake) : unattached_completes(s);
}

// Whether simulated entry `s` completes with no time passing, as the device and not the program has
// it: no timer, unless its cancel was requested (the interpreter's `lands`).
static int slot_lands(const WeirSlot *s) {
    if (__atomic_load_n(&s->loopback, __ATOMIC_RELAXED)) return 0;
    return (s->once && s->cancel) || ((!dev_timer(s->pend.op) || s->woken) && weir_rt_sim_enabled(&s->pend));
}

// Whether some entry of `rt` lands: what a `WAIT_NEXT` waiter re-reads on the simulated device.
static int listed_lands(WeirSlotsRt *rt) {
    for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) {
        if (slot_lands(slot_at(rt, j - 1))) return 1;
    }
    return 0;
}

// Whether the simulated clock moves as entry `s` completes: a timer's, or a wait's at its deadline,
// whose cancel was not requested. A `Loopback` one's is the program's.
static int slot_takes_time(const WeirSlot *s) {
    if (dev_real || __atomic_load_n(&s->loopback, __ATOMIC_RELAXED) || (s->once && s->cancel)) return 0;
    return slot_due(s) >= 0;
}

// Whether some listed entry completes now: what a `WAIT_REAP` waiter re-reads. With threads at once one
// that takes time only where the table is quiet (`waiter_ready`).
static int listed_ready(WeirSlotsRt *rt) {
    int64_t wake = sleep_next();
    int quiet = serial_head ? 1 : -1;
    for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) {
        const WeirSlot *s = slot_at(rt, j - 1);
        if (!listed_completes(s, 0, wake)) continue;
        if (!slot_takes_time(s)) return 1;
        if (quiet < 0) quiet = table_quiet(rt, NULL);
        if (quiet) return 1;
    }
    return 0;
}

// Whether an entry of `rt` completes now that `listed_ready` holds back.
static int listed_timer(WeirSlotsRt *rt) {
    int64_t wake = sleep_next();
    for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) {
        if (listed_completes(slot_at(rt, j - 1), 0, wake)) return 1;
    }
    return 0;
}

// Whether every op of `rt` in flight waits for a reap alone: each is listed, so none waits on a
// worker's ring, and none is a timer that reached no worker, which time completes.
static int all_listed(WeirSlotsRt *rt) {
    int64_t n = 0;
    for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) {
        const WeirSlot *s = slot_at(rt, j - 1);
        if (!listed_sim(s)) return 0;
        n++;
    }
    return n == __atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST);
}

// Unlinks listed entry `j` (index + 1) of `rt`, whose predecessor is `prev` (index + 1, 0 for
// the head).
static void inflight_unlink(WeirSlotsRt *rt, int64_t prev, int64_t j) {
    WeirSlot *s = slot_at(rt, j - 1);
    if (prev) slot_at(rt, prev - 1)->next_free = s->next_free;
    else __atomic_store_n(&rt->inflight_head, s->next_free, __ATOMIC_RELAXED);
    if (rt->inflight_tail == j) rt->inflight_tail = prev;
    timed_last.table = 0;
    if (timed_count.table == rt->id) timed_count.n -= slot_timed(s);
}

// Unlinks the `n`th (from 0, in submission order) listed `Loopback` entry that completes now
// (`listed_completes`) or, `timed`, that has a deadline (`slot_timed`); its index, or -1 when there
// are not that many.
static int64_t listed_take(WeirSlotsRt *rt, int64_t n, int timed) {
    int64_t prev = 0, wake = sleep_next();
    int64_t j = rt->inflight_head;
    while (j) {
        WeirSlot *s = slot_at(rt, j - 1);
        if (timed ? slot_timed(s) : listed_completes(s, 1, wake)) {
            if (n == 0) {
                inflight_unlink(rt, prev, j);
                return j - 1;
            }
            n--;
        }
        prev = j;
        j = s->next_free;
    }
    return -1;
}

// How `inflight_complete` completes an entry: as the device does, or as the program names it on
// the loopback network (R-Device clause 12): `slot_fail_at`'s errno, `slot_short_at`'s draw,
// `slot_end_at`'s errno for a wait that has a deadline.
enum { FINISH_DEVICE, FINISH_FAIL, FINISH_SHORT, FINISH_END };
#endif

// The ops a fault may fail: those whose kind has one (R-Device clause 9; `DeviceOp::fault`).
static int dev_faultable(int64_t op) {
    switch (op) {
    case WEIR_DEV_RECV:
    case WEIR_DEV_SEND:
    case WEIR_DEV_ACCEPT:
    case WEIR_DEV_READ_AT:
    case WEIR_DEV_WRITE_AT:
    case WEIR_DEV_CONNECT:
    case WEIR_DEV_POLL:
    case WEIR_DEV_SEND_TO:
    case WEIR_DEV_RECV_FROM:
        return 1;
    default:
        return 0;
    }
}

#if !defined(WEIR_RT_SIM)
// The bytes byte op `p` would move if it completed now and succeeded, or -1 when it is no byte op
// or would fail (its errors then take precedence, as in the interpreter's `device_io`).
int64_t weir_rt_sim_full(const WeirPending *p) {
    if (sim_operand_err(p)) return -1;
    switch (p->op) {
    case WEIR_DEV_RECV: {
        const WeirDesc *c = desc_open(pending_fd(p));
        if (c && c->kind == DESC_PIPE && c->stream != 0)
            return (int64_t)proc_there(&procs[c->proc], c->stream - 1, (size_t)p->len);
        if (!c || c->kind != DESC_CONN) return -1;
        return (int64_t)c->data.len < p->len ? (int64_t)c->data.len : p->len;
    }
    case WEIR_DEV_SEND: {
        const WeirDesc *c = desc_open(pending_fd(p));
        if (c && c->kind == DESC_PIPE && c->stream == 0 && procs[c->proc].end > sim_clock) return p->len;
        if (!c || c->kind != DESC_CONN || c->peer_closed || c->shut_write || c->reset) return -1;
        return p->len;
    }
    case WEIR_DEV_READ_AT:
    case WEIR_DEV_WRITE_AT: {
        int write = p->op == WEIR_DEV_WRITE_AT;
        const WeirDesc *f = desc_open(pending_fd(p));
        if (!f || sim_positional_err(f, write) || (uint64_t)p->len > (uint64_t)(INT64_MAX - p->x)) {
            return -1;
        }
        if (write) return p->len;
        int64_t have = (int64_t)fs_nodes[f->node].data.len;
        int64_t avail = have > p->x ? have - p->x : 0;
        return avail < p->len ? avail : p->len;
    }
    default:
        return -1;
    }
}
#endif

#if !defined(WEIR_RT_SCHED)
// Completes the unlinked simulated entry `i` of `rt`, which `slot_completes` admitted: counts it
// out of flight, does its device access now, readies its continuation with the completion held in
// the entry until `slot_take`, counts it in `reaped`, and wakes the registry. A cancel requested on
// an op not enabled cancels it; else `finish` with `x` fails a faultable op with errno `x`
// (FINISH_FAIL), ends a wait with it, moving nothing (FINISH_END), or moves `1 + x mod (m - 1)` of
// the `m > 1` bytes a byte op would move (FINISH_SHORT). A wait the device completes with its op not
// enabled is one at its deadline: the clock moves there and it answers ETIMEDOUT. On an enabled
// `Reactor` op the next `--coins` answer picks the request or the completion, the interpreter's
// `device-cancel` choice, so by default the completion wins. Under the runtime lock.
static void inflight_complete(WeirSlotsRt *rt, int64_t i, int finish, int64_t x) {
    WeirSlot *s = slot_at(rt, i);
    if (!dev_real && !__atomic_load_n(&s->loopback, __ATOMIC_RELAXED)) {
        int ends = slot_takes_time(s);
        rt->timers_ended = !ends ? 0 : rt->timers_ended < TURN_TAKES ? rt->timers_ended + 1 : TURN_TAKES;
        rt->timers_gave = 0;
    }
    __atomic_sub_fetch(&rt->inflight, 1, __ATOMIC_SEQ_CST);
    int64_t full;
    // The child it waits for does something before its deadline: that is now.
    int64_t comes = sim_comes(&s->pend);
    if (comes != INT64_MAX && finish != FINISH_END && !(s->once && s->cancel) &&
        (__atomic_load_n(&s->loopback, __ATOMIC_RELAXED) ||
         comes <= weir_dev_until(s->pend.op, s->pend.x, s->pend.y))) {
        weir_rt_sim_clock_to(comes);
    }
    // A wake that answered `true` is never undone by a cancel (R-Device clause 6).
    if (s->once && s->cancel && !s->woken &&
        (dev_timer(s->pend.op) || !weir_rt_sim_enabled(&s->pend) ||
         (!__atomic_load_n(&s->loopback, __ATOMIC_RELAXED) && coin_answer()))) {
        // A cancelled op, any sleep or timed park nobody woke included, is not run; its continuation is cancelled. A close
        // still closes its descriptor (the interpreter's `device_io` on cancel).
        if (s->pend.op == WEIR_DEV_CLOSE) weir_rt_sim_close(s->pend.x);
        s->done = (WeirCompletion){0, 0, 1};
    } else if (finish == FINISH_END || (finish == FINISH_FAIL && dev_faultable(s->pend.op))) {
        s->done = (WeirCompletion){.tag = 1, .val = x};
    } else if (!dev_timer(s->pend.op) && !weir_rt_sim_enabled(&s->pend)) {
        weir_rt_sim_clock_to(pending_until(&s->pend));
        s->done = (WeirCompletion){.tag = 1, .val = weir_errno(ETIMEDOUT)};
    } else if (s->pend.op == WEIR_DEV_PARK_TIMEOUT) {
        // A woken timed park answers `true` with the clock unmoved; its timer's own completion
        // `false`, the clock moved to its deadline as a TIMEOUT's.
        if (!s->woken) weir_rt_sim_clock_to(s->pend.y);
        s->done = (WeirCompletion){0, s->woken, 0};
    } else {
        if (s->pend.op == WEIR_DEV_TIMEOUT) weir_rt_sim_clock_to(s->pend.y);
        // What the op leaves unsynced is in its process's cache (R-Device clause 13).
        int64_t by = label_of(rt, s->cont, 0);
        if (finish == FINISH_SHORT && s->pend.op == WEIR_DEV_SEND_TO) {
            WeirPending q = s->pend;
            q.y = 1 + (x % 3 + 3) % 3;
            weir_rt_sim_complete(&q, by, &s->done);
        } else if (finish == FINISH_SHORT && (full = weir_rt_sim_full(&s->pend)) > 1) {
            WeirPending q = s->pend;
            int64_t m = x % (full - 1);
            q.len = 1 + (m < 0 ? m + (full - 1) : m);
            weir_rt_sim_complete(&q, by, &s->done);
        } else {
            weir_rt_sim_complete(&s->pend, by, &s->done);
        }
    }
    WeirFrame *k = s->cont;
    // A descriptor a `Loopback` completion makes carries its label (R-Device clause 14).
    int64_t op = s->pend.op;
    if (__atomic_load_n(&s->loopback, __ATOMIC_RELAXED) && !s->done.cancelled && s->done.tag == 0 &&
        (op == WEIR_DEV_LISTEN || op == WEIR_DEV_CONNECT || op == WEIR_DEV_ACCEPT || op == WEIR_DEV_BIND)) {
        weir_rt_sim_label(s->done.val, label_of(rt, k, 0));
    }
    slot_set(s, tag_gen(slot_tag(s)), SLOT_DONE);
    ready_push(rt, k, (int32_t)(i + 1));
    __atomic_add_fetch(&rt->reaped, 1, __ATOMIC_SEQ_CST);
    rt_wake(); // the access may enable a `sys_run` waiting on a branch thread, not only a reaper
}

// Unlinks the listed entry that completes now (`listed_completes`) and comes first in the device's
// order (the interpreter's `enabled_inflight`): what is due now, then simulated timers by deadline,
// submission order among equals. Its index, or -1 when none completes. `who`: TAKE_TURN at the
// simulated device's own turn (`sim_turn`), where a `Loopback` entry waits for the program and a
// timer for the clock to be at its deadline, whichever sleeper comes first; TAKE_NEXT in a
// `slot_next` (`listed_land`), where every timer waits; TAKE_REAP in a `slot_reap`, where one may have to
// (`waiter_ready`).
enum { TAKE_REAP, TAKE_TURN, TAKE_NEXT };
static int64_t listed_take_first(WeirSlotsRt *rt, int who) {
    int64_t prev = 0, best = 0, best_prev = 0, best_due = 0, wake = who != TAKE_REAP ? -1 : sleep_next();
    int passes = serial_head ? 1 : -1; // whether time may
    for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) {
        const WeirSlot *s = slot_at(rt, j - 1);
        int64_t due = listed_sim(s) ? slot_due(s) : -1;
        int early = who == TAKE_NEXT ? !slot_lands(s)
                                     : who == TAKE_TURN && (__atomic_load_n(&s->loopback, __ATOMIC_RELAXED) ||
                                                            (!(s->once && s->cancel) && due > weir_rt_sim_now()));
        if (!early && listed_completes(s, 0, wake)) {
            if (who == TAKE_REAP && slot_takes_time(s)) {
                if (passes < 0) passes = table_quiet(rt, NULL) || !others_go_on(NULL);
                if (!passes) {
                    prev = j;
                    continue;
                }
            }
            if (!best || due < best_due) {
                best = j;
                best_prev = prev;
                best_due = due;
                if (due < 0) break; // due now: nothing after it comes first
            }
        }
        prev = j;
    }
    if (!best) return -1;
    inflight_unlink(rt, best_prev, best);
    return best - 1;
}

// Under the runtime lock: finishes entry `i` of `rt`, unlinked, a timer that reached no worker,
// woken, cancelled or due, as a worker's timer answers: a cancel's ECANCELED, else a sleep's end
// or a timed park's ETIME (`slot_finish` answers `true` once woken).
static void unattached_finish(WeirSlotsRt *rt, int64_t i) {
    const WeirSlot *s = slot_at(rt, i);
    int cancelled = s->cancel && !s->woken;
    __atomic_sub_fetch(&unattached_timers, 1, __ATOMIC_SEQ_CST);
    slot_ready(rt, i, slot_finish(rt, i, !cancelled && s->pend.op == WEIR_DEV_TIMEOUT, cancelled ? ECANCELED : ETIME));
}

// Under the runtime lock, on a real backend: applies every timer that reached no worker and
// completes now, in every table, readying its continuation; how many. The caller wakes who waits
// for them (`rt_wake`).
static int unattached_apply(void) {
    int n = 0;
    if (!dev_real || !__atomic_load_n(&unattached_timers, __ATOMIC_SEQ_CST)) return 0;
    for (WeirSlotsRt *rt = live_tables; rt; rt = rt->live_next) {
        int64_t prev = 0;
        for (int64_t j = rt->inflight_head, next; j; j = next) {
            next = slot_at(rt, j - 1)->next_free;
            if (listed_sim(slot_at(rt, j - 1)) || !unattached_completes(slot_at(rt, j - 1))) {
                prev = j;
                continue;
            }
            inflight_unlink(rt, prev, j);
            unattached_finish(rt, j - 1);
            n++;
        }
    }
    return n;
}

// Completes the first listed entry that completes now (`listed_take_first`): a simulated one as
// the device does, one that reached no worker with the result it holds. 0 when none does. Under
// the runtime lock.
static int listed_reap(WeirSlotsRt *rt) {
    int64_t i = listed_take_first(rt, TAKE_REAP);
    if (i < 0) return 0;
    WeirSlot *s = slot_at(rt, i);
    if (listed_sim(s)) {
        inflight_complete(rt, i, FINISH_DEVICE, 0);
    } else {
        unattached_finish(rt, i);
        listed_wake();
    }
    return 1;
}

// Under the runtime lock, on the simulated device: completes every entry of `rt` that lands, one
// after another (the interpreter's `complete_landed`). Whether there was one.
static int listed_land(WeirSlotsRt *rt) {
    int any = 0;
    for (int64_t i; (i = listed_take_first(rt, TAKE_NEXT)) >= 0; any = 1) inflight_complete(rt, i, FINISH_DEVICE, 0);
    return any;
}

// Under the runtime lock: a serialised thread gives way to one beside it before it completes another
// timer, once between two, when `TURN_TAKES` of them or more ended in a row (the interpreter's
// `before_reap`): tasks that poll with a timer leave the table quiet each time, and never wait.
static void reap_gives_way(WeirSlotsRt *rt, int64_t need) {
    while (serial_me && rt->timers_ended >= TURN_TAKES && !rt->timers_gave &&
           __atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST)) {
        WeirSerial *to = serial_beside(rt);
        if (!to) return;
        rt->timers_gave = 1;
        block_giving(WAIT_REAP, rt, need, to, INT64_MAX);
    }
}

// What a turn of the simulated device moves its clock on by: the interpreter's `TURN`.
enum { TURN_NS = 61000 };

// Under the runtime lock: a turn of the simulated device completes what it can now of table `rt`
// and of those made before it, the oldest first.
static void sim_turn_tables(WeirSlotsRt *rt) {
    if (!rt) return;
    sim_turn_tables(rt->live_next);
    for (int64_t i; (i = listed_take_first(rt, TAKE_TURN)) >= 0;) inflight_complete(rt, i, FINISH_DEVICE, 0);
}

// The simulated device's turn (`device_turn`, the interpreter's): its clock moves on by `TURN_NS`,
// and it completes what it can now of every table, as a real backend's poll does.
static void sim_turn(void) {
    rt_enter();
    weir_rt_sim_clock_to(weir_rt_sim_deadline(TURN_NS));
    sim_turn_tables(live_tables);
    rt_leave();
}

// Under the runtime lock, on the simulator: the device completes the listed timer, or the wait at
// its deadline, that comes before `wake`, a sleep's, or the earliest where no thread sleeps, `wake`
// negative (the interpreter's `fire_timer`, decision 16214), as a real backend's worker completes an
// op with no reap: when no thread can run (`deadlock_check`, `serial_pass`), so a
// thread waiting in `slot_next` takes its task before the sleeper wakes, and off a `par` before a
// sleep of its own ends (`sim_wait`) (decision 11797). A `Loopback` timer completes only when
// reaped: its completion is the program's (R-Device clause 11). Tables are newest first, so a
// later one wins a tie across tables: the oldest table and entry win, as in the interpreter. 1
// when one completed.
static int timer_fire(int64_t wake) {
    WeirSlotsRt *best_rt = NULL;
    int64_t best = 0, best_prev = 0, best_due = wake < 0 ? INT64_MAX : wake;
    for (WeirSlotsRt *rt = live_tables; rt; rt = rt->live_next) {
        int64_t prev = 0, at = 0, at_prev = 0, at_due = 0;
        for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) {
            const WeirSlot *s = slot_at(rt, j - 1);
            int64_t due = -1;
            if (listed_sim(s) && !__atomic_load_n(&s->loopback, __ATOMIC_RELAXED)) due = slot_due(s);
            if (due >= 0 && (!at || due < at_due)) {
                at = j;
                at_prev = prev;
                at_due = due;
            }
            prev = j;
        }
        if (at && (at_due < best_due || ((best_rt || wake < 0) && at_due == best_due))) {
            best_rt = rt;
            best = at;
            best_prev = at_prev;
            best_due = at_due;
        }
    }
    if (!best_rt) return 0;
    inflight_unlink(best_rt, best_prev, best);
    inflight_complete(best_rt, best - 1, FINISH_DEVICE, 0);
    return 1;
}

// `slot_reap`'s wait on a thread of a threaded `par` that owns a device worker, with no lock
// (decision 1740), when nothing is listed: as `next_nap`, it naps in the table's `napping` bitmap
// and pumps its own worker, and leaves when a completion was applied here, a continuation was
// queued on its shard (handed to it, or its own completion's), or it was chosen to look for work
// (`next_notify`: a push past what an idle owner takes next, the table going quiet or idle, an
// entry that reached no worker). Completions other threads apply do not wake it: their
// continuations are those threads' own, so a reaper is woken by its own batches only. `need` is
// the count `slot_reap` read before it found ops in flight.
static void reap_nap(WeirSlotsRt *rt, WeirShard *me, int64_t need, int passed) {
    nap_begin(rt, me);
    // What was queued before it lay down it was not chosen for: it is sent to look, but once, not
    // where it `passed` a choice on.
    if (!passed && !__atomic_load_n(&rt->watch, __ATOMIC_SEQ_CST) && choice_waits(rt, CHOICE_ANY)) nap_claim(me, CHOICE_ANY);
    // Invariant: a reaper applies its own due completions even when it leaves at once. One that
    // finds its own queue non-empty (or is chosen) pumps without waiting first: a loop that reaps
    // before it takes (`slot_next`) came back here at once, never applying its own timers, while
    // its queued continuation, an idle owner's next, was no other thread's to take (decision 11704).
    if (nap_woken(me)) dev_pump_idle(me, INT64_MAX);
    while (__atomic_load_n(&rt->reaped, __ATOMIC_SEQ_CST) == need && shard_len(me) == 0 &&
           __atomic_load_n(&me->choice, __ATOMIC_SEQ_CST) == NAP_OPEN) {
        dev_pump_idle(me, INT64_MAX);
    }
    // The choice stays with the thread until its loop takes (`taken_next`) or reaps again.
    nap_end(rt, me);
    if (__atomic_load_n(&rt->reaped, __ATOMIC_SEQ_CST) == need) {
        rt_enter();
        listed_reap(rt); // else it answers 1 with nothing completed
        rt_leave();
    }
}

// Completes one in-flight op: the oldest listed one that completes now, else the first a worker
// applies (real backend: the owner of an op applies its completion, which bumps `reaped`,
// `dev_apply_batch`, and wakes the registry when `reap_waiters` counts a reaper, counted before it
// reads `reaped`; a listed entry another thread completes bumps it too, `listed_wake` and
// `inflight_complete`). Its continuation is readied with the completion held in the entry until
// `slot_take`. With none complete it blocks until one does (the interpreter's `ReapWait`; on a
// real backend until any entry of the table completes, on whichever thread) or, simulated, until
// nothing is left in flight (decision 3792); when only simulated entries are in flight, off a
// threaded `par` nothing can enable one, so that is a deadlock. A `Reactor` op and a `Loopback`
// one share a table, each completed as its own device completes it. 0 when nothing is in flight,
// else 1, as in the interpreter; a thread napping in `reap_nap` answers 1 when it leaves to run
// work it was given before any op completed.
int64_t weir_rt_slot_reap(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    // The count a "none" answer carried is from before this reap.
    WeirShard *mine = par_mode ? my_shard(rt) : NULL;
    if (mine) mine->none_inflight = -1;
    rt_enter();
    // `reaped` is read before the in-flight count: a worker applies its batch without the runtime
    // lock and counts an entry out of flight before it counts it in `reaped` (`slot_ready`), so a
    // completion this reap sees in flight moves `reaped` past `need`. Read the other way round, a
    // completion between the two reads that emptied the table left `need` equal to the final
    // count, and the reaper waited for a completion that would never come (decision 3710).
    int64_t need = __atomic_load_n(&rt->reaped, __ATOMIC_SEQ_CST);
    reap_gives_way(rt, need);
    if (!__atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST)) {
        rt_leave();
        return 0;
    }
    if (!listed_reap(rt)) {
        WeirShard *me = reap_sleeps() ? mine : NULL;
        // Alone, with nothing queued to go back to, it waits for a completion and no choice: for its
        // own worker's, where it has one, which nobody but that worker tells it of.
        if (par_mode == PAR_ALONE && !me->duty && shard_len(me) <= 0) {
            if (dev_w >= 0 && !rt->inflight_head) {
                while (__atomic_load_n(&rt->reaped, __ATOMIC_SEQ_CST) == need) dev_pump(INT64_MAX);
                rt_leave();
                return 1;
            }
            me = NULL;
        }
        // Invariant (R-Cont): a reaper chosen for work, back here without having looked for it
        // (a loop that reaps before it takes), passes the choice on to another sleeper, which a
        // single choice finds in `slot_next` when one waits there (decision 11705).
        int passed = me && me->duty;
        if (passed) duty_end(rt, me);
        if (me && !rt->inflight_head && dev_w >= 0 && me->idx < SHARD_BITS) {
            rt_leave();
            reap_nap(rt, me, need, passed);
            return 1;
        }
        if (!par_mode && (!dev_real || all_listed(rt))) weir_rt_deadlock();
        int queued = 0;
        if (me) {
            __atomic_add_fetch(&rt->locked_sleepers, 1, __ATOMIC_SEQ_CST);
            __atomic_add_fetch(&rt->sleepers, 1, __ATOMIC_SEQ_CST);
            // Counted first, then a scan of every shard, as `slot_next` does: a push it misses
            // chooses it (`next_notify`), and one already queued sends it back to run it, once:
            // having passed a choice on, it waits.
            for (WeirShard *s = shards_of(rt); s && !queued && !passed; s = shard_next(s)) {
                queued = shard_len(s) > 0;
            }
        }
        if (!queued) {
            __atomic_add_fetch(&reap_waiters, 1, __ATOMIC_SEQ_CST);
            uint64_t choice = block_giving(WAIT_REAP, rt, need, NULL, INT64_MAX);
            if (me) duty_add(me, choice);
            __atomic_sub_fetch(&reap_waiters, 1, __ATOMIC_SEQ_CST);
        }
        if (me) {
            __atomic_sub_fetch(&rt->sleepers, 1, __ATOMIC_SEQ_CST);
            __atomic_sub_fetch(&rt->locked_sleepers, 1, __ATOMIC_SEQ_CST);
        }
        if (dev_real) {
            // It may answer 1 with nothing completed: sent back to what is queued, it owes that a look.
            if (__atomic_load_n(&rt->reaped, __ATOMIC_SEQ_CST) == need && !listed_reap(rt) && queued) {
                duty_add(me, CHOICE_ANY);
            }
        } else {
            while (!listed_reap(rt)) {
                if (!__atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST)) {
                    rt_leave(); // a sibling completed the last entry in flight
                    return 0;
                }
                __atomic_add_fetch(&reap_waiters, 1, __ATOMIC_SEQ_CST);
                block_on(WAIT_REAP, rt, need);
                __atomic_sub_fetch(&reap_waiters, 1, __ATOMIC_SEQ_CST);
            }
        }
    }
    rt_leave();
    return 1;
}

// `slot_enabled[lb]`: the `Loopback` in-flight entries of the table whose op completes now
// (enabled, or a `once` op whose cancel was requested), in submission order: what `slot_reap_at`
// indexes.
int64_t weir_rt_slot_enabled(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    rt_enter();
    int64_t n = 0, wake = sleep_next();
    for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) {
        if (listed_completes(slot_at(rt, j - 1), 1, wake)) n++;
    }
    rt_leave();
    return n;
}

// Completes the `n`th entry `slot_enabled` counts, or `slot_timed` for FINISH_END, as `finish` and
// `x` say, and answers 1; 0 when `n` is not below that count, completing nothing.
static int64_t slot_finish_at(WeirSlots *t, int64_t n, int finish, int64_t x) {
    WeirSlotsRt *rt = rt_of(t);
    if (par_mode) my_shard(rt)->none_inflight = -1;
    rt_enter();
    int64_t i = n < 0 ? -1 : listed_take(rt, n, finish == FINISH_END);
    if (i >= 0) inflight_complete(rt, i, finish, x);
    rt_leave();
    return i >= 0;
}

// `slot_reap_at[lb](self.s, n)`: completes the `n`th entry `slot_enabled` counts, the program's
// choice rather than the device's (R-Device clause 11).
int64_t weir_rt_slot_reap_at(WeirSlots *t, int64_t n) {
    return slot_finish_at(t, n, FINISH_DEVICE, 0);
}

// `slot_fail_at[lb](self.s, n, e)`: completes it with `Err(e)` when its op's kind has a fault,
// else as `slot_reap_at`.
int64_t weir_rt_slot_fail_at(WeirSlots *t, int64_t n, int64_t e) {
    return slot_finish_at(t, n, FINISH_FAIL, e);
}

// `slot_short_at[lb](self.s, n, r)`: completes it moving `1 + r mod (m - 1)` of the `m > 1` bytes a
// byte op would move, misplaces a datagram (`sim_send_to`), else as `slot_reap_at`.
int64_t weir_rt_slot_short_at(WeirSlots *t, int64_t n, int64_t r) {
    return slot_finish_at(t, n, FINISH_SHORT, r);
}

// `slot_bytes_at[lb](self.s, n)` (R-Device clause 12): of the `n`th entry `slot_enabled` counts,
// -1 when its op's kind has no fault (R-Device clause 9) or there is none; else the bytes a
// `recv` or `send` would move whole now (`device_full`), -2 for a datagram sent, -3 for a receive or
// poll that only datagrams held back enable, 0 for any other op or one that would fail first.
int64_t weir_rt_slot_bytes_at(WeirSlots *t, int64_t n) {
    WeirSlotsRt *rt = rt_of(t);
    rt_enter();
    int64_t r = -1, wake = sleep_next();
    for (int64_t j = rt->inflight_head; j && n >= 0; j = slot_at(rt, j - 1)->next_free) {
        WeirSlot *s = slot_at(rt, j - 1);
        if (!listed_completes(s, 1, wake)) continue;
        if (n-- > 0) continue;
        // A file op's faults are a disk's (systems.md §21.14): no network fault applies.
        int64_t op = s->pend.op;
        // A datagram goes whole, and a world misplaces it instead.
        if (op == WEIR_DEV_SEND_TO) {
            r = -2;
        } else if ((op == WEIR_DEV_RECV_FROM || op == WEIR_DEV_POLL) && weir_rt_sim_only_held(&s->pend)) {
            r = -3;
        } else if (dev_faultable(op) && op != WEIR_DEV_READ_AT && op != WEIR_DEV_WRITE_AT &&
                   op != WEIR_DEV_RECV_FROM) {
            int64_t full = op == WEIR_DEV_RECV || op == WEIR_DEV_SEND ? weir_rt_sim_full(&s->pend) : 0;
            r = full < 0 ? 0 : full;
        }
        break;
    }
    rt_leave();
    return r;
}

// `slot_timed[lb](self.s)`: how many `Loopback` waits in flight have a deadline, enabled or not
// (R-Device clause 11). A world asks at every step, so they are counted once and the count kept.
int64_t weir_rt_slot_timed(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    rt_enter();
    if (timed_count.table != rt->id) {
        timed_count.table = rt->id;
        timed_count.n = 0;
        for (int64_t j = rt->inflight_head; j; j = slot_at(rt, j - 1)->next_free) timed_count.n += slot_timed(slot_at(rt, j - 1));
    }
    int64_t n = timed_count.n;
    rt_leave();
    return n;
}

// `slot_until_at[lb](self.s, n)`: the deadline of the `n`th of those, in submission order, as its op
// was given it; INT64_MAX when there is none. A world asks for each in turn: from the last one on, all
// of them cost one walk.
int64_t weir_rt_slot_until_at(WeirSlots *t, int64_t n) {
    WeirSlotsRt *rt = rt_of(t);
    rt_enter();
    int64_t r = INT64_MAX;
    int on = timed_last.table == rt->id && timed_last.n <= n;
    int64_t i = on ? timed_last.n : 0;
    for (int64_t j = on ? timed_last.at : rt->inflight_head; j && n >= 0; j = slot_at(rt, j - 1)->next_free) {
        const WeirSlot *s = slot_at(rt, j - 1);
        if (!slot_timed(s) || i++ < n) continue;
        r = pending_until(&s->pend);
        timed_last.table = rt->id;
        timed_last.n = n;
        timed_last.at = j;
        break;
    }
    rt_leave();
    return r;
}

// `slot_end_at[lb](self.s, n, e)`: ends it with `Err(e)`, moving nothing.
int64_t weir_rt_slot_end_at(WeirSlots *t, int64_t n, int64_t e) {
    return slot_finish_at(t, n, FINISH_END, e);
}

// `slot_label_at[lb](self.s, n, peer)` (R-Device clause 14): of the `n`th entry `slot_enabled`
// counts, the label it carries, or with `peer` the label of the socket its op reaches: a
// connection's peer for a recv, send or poll, the listener a connect's address names. -1 when
// it reaches none (any other op, a closed peer, no listener) or there is no such entry.
int64_t weir_rt_slot_label_at(WeirSlots *t, int64_t n, uint8_t peer) {
    WeirSlotsRt *rt = rt_of(t);
    rt_enter();
    int64_t r = -1, wake = sleep_next();
    for (int64_t j = rt->inflight_head; j && n >= 0; j = slot_at(rt, j - 1)->next_free) {
        WeirSlot *s = slot_at(rt, j - 1);
        if (!listed_completes(s, 1, wake)) continue;
        if (n-- > 0) continue;
        r = peer ? weir_rt_sim_peer_label(&s->pend) : label_of(rt, s->cont, 0);
        break;
    }
    rt_leave();
    return r;
}
#endif

#if !defined(WEIR_RT_SIM)
// Whether node `x` is a linked file holding unsynced writes: what a crash settles.
static int fs_dirty(const SimNode *x) {
    return x->kind == SIM_FILE && x->links && x->nunsynced > 0;
}

// The interpreter's `item_names`: marks in `mark[0..fs_nnames)` the unsynced name changes that
// are process `who`'s item (-1: every process's), those its ops made with each change standing on
// one marked or under one, whoever made it; answers how many.
static int64_t fs_item_names(int64_t who, uint8_t *mark) {
    int64_t n = 0;
    for (int64_t i = 0; i < fs_nnames; i++) {
        mark[i] = (uint8_t)(who == -1 || fs_names[i].by == who);
        n += mark[i];
    }
    if (n == 0 || n == fs_nnames) return n;
    return n + fs_names_spread(mark, 0);
}

// The interpreter's `names_outcomes`: in how many ways a crash can leave the unsynced name
// changes `mark` marks, a doomed one always taken back: lost or kept, and with two or more not
// doomed the last taken back.
static int64_t fs_names_outcomes(const uint8_t *mark) {
    int64_t live = 0;
    for (int64_t i = 0; i < fs_nnames; i++) live += mark[i] && !fs_names[i].doomed;
    return live == 0 ? 1 : live == 1 ? 2 : 3;
}

// The outcomes past which `SIM_LENGTHS` is the next (the interpreter's `tears`): lost, kept, and,
// when one of file `x`'s unsynced writes is not doomed, the last torn three ways (one for a write of
// one byte or a length, none when it is the only one; the third only when it grew the file).
static int64_t fs_tears(const SimNode *x) {
    int64_t live = 0, last = -1;
    for (int64_t i = 0; i < x->nunsynced; i++) {
        if (x->unsynced[i].doomed) continue;
        live++;
        last = i;
    }
    if (last < 0) return 1;
    const SimWrite *w = &x->unsynced[last];
    if (w->len <= 1) return live == 1 ? 2 : 3;
    return w->off + w->len > w->before ? 5 : 4;
}

// Whether file `x` holds a change of length and a write, neither doomed, which the disk may part and
// no other outcome does (the interpreter's `lengths_part`): not where the one write is the last and
// of one byte, which a tear loses.
static int fs_lengths_part(const SimNode *x) {
    int64_t lengths = 0, writes = 0;
    const SimWrite *last = NULL;
    for (int64_t i = 0; i < x->nunsynced; i++) {
        const SimWrite *w = &x->unsynced[i];
        if (w->doomed) continue;
        if (w->to >= 0) lengths++;
        else writes++;
        last = w;
    }
    return lengths && writes && !(writes == 1 && last->to < 0 && last->len <= 1);
}

// Whether file `x` holds two writes not doomed, of which the disk may write the later alone, which is
// not all kept: not where a later one covers the oldest (the interpreter's `has_hole`).
static int fs_has_hole(const SimNode *x) {
    const SimWrite *first = NULL;
    int later = 0;
    for (int64_t i = 0; i < x->nunsynced; i++) {
        const SimWrite *w = &x->unsynced[i];
        if (w->doomed || w->to >= 0) continue;
        if (!first) {
            first = w;
            continue;
        }
        if (w->off <= first->off && first->off + first->len <= w->off + w->len) return 0;
        later = 1;
    }
    return later;
}

// The interpreter's `file_outcomes`: in how many ways a crash can leave file `x`'s unsynced writes.
static int64_t fs_file_outcomes(const SimNode *x) {
    return fs_tears(x) + fs_lengths_part(x) + fs_has_hole(x);
}

// The interpreter's `file_of`: the first linked file holding an unsynced write process `who`'s op
// made (-1: any), or -1.
static int64_t fs_file_of(int64_t who) {
    int64_t first = -1, kept = 0;
    for (int64_t k = 0; k < fs_nlisted; k++) {
        int64_t i = fs_listed[k];
        SimNode *x = &fs_nodes[i];
        if (x->nunsynced == 0) {
            x->listed = 0;
            continue;
        }
        fs_listed[kept++] = i;
        if (!fs_dirty(x) || (first >= 0 && first < i)) continue;
        for (int64_t j = 0; j < x->nunsynced; j++) {
            if (who != -1 && x->unsynced[j].by != who) continue;
            first = i;
            break;
        }
    }
    fs_nlisted = kept;
    return first;
}

static int64_t disk_unsynced(int64_t who) {
    if (fs_nnames > 0) {
        uint8_t *mark = (uint8_t *)raw_grow(NULL, (size_t)fs_nnames, 1);
        int64_t n = fs_item_names(who, mark) > 0 ? fs_names_outcomes(mark) : 0;
        free(mark);
        if (n > 0) return n;
    }
    int64_t i = fs_file_of(who);
    return i < 0 ? 0 : fs_file_outcomes(&fs_nodes[i]);
}

// `disk_unsynced[lb](who)` (R-Device clause 13): in how many ways a crash of process `who` (-1:
// the whole machine) can leave its first item of the simulated tree holding what no sync made
// durable, 0 when there is none: its unsynced name changes (`fs_item_names`), one item, then each
// linked file holding an unsynced write of its, whole.
int64_t weir_rt_disk_unsynced(int64_t who) {
    rt_enter();
    int64_t n = disk_unsynced(who);
    rt_leave();
    return n;
}

// File `x`'s unsynced writes left as a crash with outcome `how` leaves them
// (`fs_settle_writes`); then it is synced.
static void fs_settle_file(SimNode *x, int64_t how) {
    if (how == fs_tears(x) && fs_lengths_part(x)) how = SIM_LENGTHS;
    else if (how == fs_file_outcomes(x) - 1 && fs_has_hole(x)) how = SIM_HOLE;
    else if (how >= SIM_LENGTHS) how = SIM_LENGTHS - 1;
    fs_settle_writes(&x->data, x->unsynced, x->nunsynced, how);
    fs_forget(x);
}

// `disk_settle[lb](who, how)` (R-Device clause 13; the interpreter's `disk_settle`): the first
// item `disk_unsynced(who)` describes, the name changes before any file, is left as a crash with
// outcome `how` leaves it (name changes: 0 or less all taken back, 1 the doomed ones, 2 or more
// those and the last not doomed), and made durable; `disk_unsynced(who)` of what is left.
int64_t weir_rt_disk_settle(int64_t who, int64_t how) {
    rt_enter();
    uint8_t *mark = fs_nnames > 0 ? (uint8_t *)raw_grow(NULL, (size_t)fs_nnames, 1) : NULL;
    if (mark && fs_item_names(who, mark) > 0) {
        int64_t k;
        SimNames *cs = fs_names_take(mark, &k);
        int64_t last = -1;
        for (int64_t i = 0; i < k; i++)
            if (!cs[i].doomed) last = i;
        SimNames *gone = (SimNames *)raw_grow(NULL, (size_t)k, sizeof(SimNames));
        SimNames *kept = (SimNames *)raw_grow(NULL, (size_t)k, sizeof(SimNames));
        int64_t ngone = 0, nkept = 0;
        for (int64_t i = 0; i < k; i++) {
            int lost = how <= 0 || cs[i].doomed || (how >= 2 && i == last);
            if (lost) gone[ngone++] = cs[i];
            else kept[nkept++] = cs[i];
        }
        free(cs);
        // The crash takes the error a failed sync of a directory they changed left.
        for (int64_t i = 0; i < ngone; i++)
            for (int j = 0; j < gone[i].nedits; j++) fs_nodes[gone[i].e[j].dir].failed = 0;
        for (int64_t i = 0; i < nkept; i++)
            for (int j = 0; j < kept[i].nedits; j++) fs_nodes[kept[i].e[j].dir].failed = 0;
        // The lost taken back first, so no node they link again is reclaimed meanwhile.
        fs_names_undo(gone, ngone);
        fs_names_durable(kept, nkept);
    } else {
        int64_t i = fs_file_of(who);
        if (i >= 0) {
            fs_settle_file(&fs_nodes[i], how);
            fs_nodes[i].failed = 0;
        }
    }
    free(mark);
    int64_t n = disk_unsynced(who);
    rt_leave();
    return n;
}

// Node `n` and every open descriptor of it owe a failed sync's error, which Linux's errseq reports
// once to each open file description (the interpreter's `mark_failed`, decision 5415).
static void fs_mark_failed(int64_t n) {
    fs_nodes[n].failed = 1;
    for (int64_t i = desc_first; i >= 0; i = descs[i].after)
        if ((descs[i].kind == DESC_FILE || descs[i].kind == DESC_DIR) && descs[i].node == n)
            descs[i].failed = 1;
}

// `disk_lose[lb](f, how)` (R-Device clause 13; the interpreter's `disk_lose`): what a failed sync
// of `*f` was to make durable, a file's unsynced writes or a directory's unsynced name changes
// with each later one that stands on one of them (`fs_names_stand`), is doomed (`how`
// 0 or less) or taken back now (1 or more), and `*f`'s node and every open descriptor of it owe
// the error (`fs_mark_failed`): their next sync answers EIO. 1 if there was any, else 0.
int64_t weir_rt_disk_lose(const int64_t *f, int64_t how) {
    rt_enter();
    int64_t any = 0;
    const WeirDesc *d = desc_open(*f);
    if (d && d->kind == DESC_FILE) {
        SimNode *x = &fs_nodes[d->node];
        any = x->nunsynced > 0;
        if (how > 0) fs_settle_file(x, 0);
        else
            for (int64_t i = 0; i < x->nunsynced; i++) x->unsynced[i].doomed = 1;
    }
    if (d && (d->kind == DESC_FILE || d->kind == DESC_DIR)) fs_mark_failed(d->node);
    if (d && d->kind == DESC_DIR && fs_nnames > 0) {
        uint8_t *mark = (uint8_t *)raw_grow(NULL, (size_t)fs_nnames, 1);
        for (int64_t i = 0; i < fs_nnames; i++) {
            mark[i] = (uint8_t)fs_names_changed(&fs_names[i], d->node);
            for (int64_t j = 0; j < i && !mark[i]; j++)
                mark[i] = (uint8_t)(mark[j] && fs_names_stand(&fs_names[i], &fs_names[j]));
            any |= mark[i];
        }
        if (how > 0) {
            int64_t k;
            SimNames *cs = fs_names_take(mark, &k);
            fs_names_undo(cs, k);
        } else {
            for (int64_t i = 0; i < fs_nnames; i++)
                if (mark[i]) fs_names[i].doomed = 1;
        }
        free(mark);
    }
    rt_leave();
    return any;
}
#endif

#if !defined(WEIR_RT_SCHED)
// Under the runtime lock: a cancel request on slot `s`, seen in flight at generation `gen`. A
// simulated entry stays in flight while the lock is held, so its request is recorded here; any
// other is the device's (`dev_cancel_slot`). The flag is read between two loads of the tag: an op
// on a worker's ring completes without the runtime lock and its slot may be reissued, and a
// reissue's flag is stored (release) after its new generation, so a flag read (acquire) with the
// tag unchanged after it is this generation's.
static void cancel_entry(WeirSlot *s, int64_t gen) {
    if (listed_sim(s) && slot_tag(s) == tag_of(gen, SLOT_INFLIGHT) && s->once) {
        __atomic_store_n(&s->cancel, 1, __ATOMIC_RELAXED);
    }
    else if (dev_real) dev_cancel_slot(s, gen);
}

// `slot_cancel`: the slot `w` names, if it is live, requests cancel on its in-flight op when that
// op is `once` (the interpreter's `e.cancel |= e.once`). A reaper waiting on it is woken.
void weir_rt_slot_cancel(WeirSlots *t, const WeirWaker *w) {
    WeirSlotsRt *rt = rt_of(t);
    rt_enter();
    int64_t i = slot_key(rt, w);
    WeirSlot *s = i >= 0 ? slot_at(rt, i) : NULL;
    // One load of generation and state: a slot reissued since the waker was made is not its op.
    int64_t tag = s ? slot_tag(s) : 0;
    if (s && tag == tag_of(w->gen, SLOT_INFLIGHT)) {
        cancel_entry(s, w->gen);
        rt_wake();
    }
    rt_leave();
}

// `slot_cancel_all`: a cancel request on every `once` op in flight in `t`, and on its blocking
// calls (R-Sys clause 7), sticky until `slot_drop`: the flag first, then the cancel eventfd, which
// a blocking call on a thread with no worker polls, then the waiters `rt_wake` finds.
void weir_rt_slot_cancel_all(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    rt_enter();
    __atomic_store_n(&rt->cancel_all, 1, __ATOMIC_SEQ_CST);
    int64_t fd1 = __atomic_load_n(&rt->cancel_fd1, __ATOMIC_SEQ_CST);
    if (fd1) weir_dev_cancel_fd_signal((int)fd1 - 1);
    for (int64_t i = 0; i < rt->len; i++) {
        WeirSlot *s = slot_at(rt, i);
        int64_t tag = slot_tag(s);
        if (tag_state(tag) != SLOT_INFLIGHT) continue;
        cancel_entry(s, tag_gen(tag));
    }
    rt_wake();
    rt_leave();
}

// Orders wakers by the age of their slots: generations come from one counter (`slot_new`).
static int waker_older(const void *a, const void *b) {
    int64_t x = ((const WeirWaker *)a)->gen, y = ((const WeirWaker *)b)->gen;
    return (x > y) - (x < y);
}

// `slot_kill`: ends label `l`'s tasks. Each continuation parked under it is readied, for its
// resumer to cancel (`slot_killed`), and each `once` op in flight under it is asked to cancel,
// as `slot_cancel` asks; from then on `slot_killed` answers true for a thread holding `l`.
void weir_rt_slot_kill(WeirSlots *t, int64_t l) {
    WeirSlotsRt *rt = rt_of(t);
    rt_enter();
    if (rt->nkilled == rt->killed_cap) {
        rt->killed_cap = rt->killed_cap ? rt->killed_cap * 2 : 8;
        rt->killed = (int64_t *)realloc(rt->killed, (size_t)rt->killed_cap * sizeof(int64_t));
        if (!rt->killed) abort();
    }
    rt->killed[rt->nkilled++] = l;
    // The parked ones are woken oldest slot first, the interpreter's table order (a freed slot's
    // index is reused, so index order is not it), once the lock is left: `slot_wake` readies by
    // compare-and-swap.
    int64_t n = 0, cap = 0;
    WeirWaker *wake = NULL;
    for (int64_t i = 0; i < rt->len; i++) {
        WeirSlot *s = slot_at(rt, i);
        int64_t tag = slot_tag(s);
        if (tag_state(tag) == SLOT_INFLIGHT && label_of(rt, s->cont, 0) == l) {
            cancel_entry(s, tag_gen(tag));
        } else if (tag_state(tag) == SLOT_PARKED && label_of(rt, s->cont, 0) == l) {
            if (n == cap) {
                cap = cap ? cap * 2 : 8;
                wake = (WeirWaker *)realloc(wake, (size_t)cap * sizeof(WeirWaker));
                if (!wake) abort();
            }
            wake[n++] = (WeirWaker){i, tag_gen(tag)};
        }
    }
    if (n > 1) qsort(wake, (size_t)n, sizeof(WeirWaker), waker_older);
    rt_wake();
    rt_leave();
    for (int64_t j = 0; j < n; j++) weir_rt_slot_wake(t, &wake[j]);
    free(wake);
}

// `slot_group_cancel(self.s, &g)`: what `slot_kill` does to a label's tasks, to the group's and,
// transitively, to each group whose parked join is a task of a group cancelled here: each such
// group's flag first, which `slot_group_cancelled` reads, so a task the cancel readies sees it;
// then a cancel request on each `once` op in flight of one of their tasks, and each parked one
// readied, oldest slot first, once the lock is left. The walk runs on the calling thread under
// the runtime lock, which `slot_group_join` holds while it publishes a join (`GROUP_JOINED`) and
// the joiner's group word (`weir_rt_slot_mark` on the group's slot): a group joins only once its
// task left the scope, so the groups form a forest by join-parking, and a group is pushed only
// while its flag is unset, which the walk sets as it pushes it, so each is visited once. Each
// slot's group word, and a group slot's joined bit, is read between two reads of its tag, so it is
// that of a continuation or join still there; no frame is read.
void weir_rt_slot_group_cancel(WeirSlots *t, const WeirWaker *g) {
    WeirSlotsRt *rt = rt_of(t);
    __atomic_store_n(&group_at(rt, g)->cancel, 1, __ATOMIC_RELEASE);
    rt_enter();
    __atomic_add_fetch(&group_walks, 1, __ATOMIC_SEQ_CST);
    group_cancel_locked(t, rt, g->slot + 1);
}

// The walk of `weir_rt_slot_group_cancel` from the group whose word is `gw`, its flag set, entered
// with the runtime lock held and counted in `group_walks`, both of which it leaves before it
// readies what it found.
static void group_cancel_locked(WeirSlots *t, WeirSlotsRt *rt, int64_t gw0) {
    int64_t n = 0, cap = 0, todo_n = 1, todo_cap = 8;
    WeirWaker *wake = NULL;
    int64_t *todo = (int64_t *)malloc((size_t)todo_cap * sizeof(int64_t));
    if (!todo) abort();
    todo[0] = gw0;
    while (todo_n > 0) {
        int64_t gw = todo[--todo_n];
        // The group's flag is stored: fenced before the scan, so a park or submit this scan
        // misses sees it (`group_cancel_seen`).
        __atomic_thread_fence(__ATOMIC_SEQ_CST);
        for (int64_t i = 0; i < rt->len; i++) {
            WeirSlot *s = slot_at(rt, i);
            int64_t tag = slot_tag(s), state = tag_state(tag);
            if (state == SLOT_GROUP) {
                int64_t live = __atomic_load_n(&s->group_live, __ATOMIC_ACQUIRE);
                if (!(live & GROUP_JOINED) || __atomic_load_n(&s->group, __ATOMIC_RELAXED) != gw) continue;
                if (__atomic_load_n(&s->cancel, __ATOMIC_ACQUIRE) || slot_tag(s) != tag) continue;
                __atomic_store_n(&s->cancel, 1, __ATOMIC_RELEASE);
                if (todo_n == todo_cap) {
                    todo_cap *= 2;
                    todo = (int64_t *)realloc(todo, (size_t)todo_cap * sizeof(int64_t));
                    if (!todo) abort();
                }
                todo[todo_n++] = i + 1;
                continue;
            }
            if (state != SLOT_INFLIGHT && state != SLOT_PARKED) continue;
            if (__atomic_load_n(&s->group, __ATOMIC_RELAXED) != gw || slot_tag(s) != tag) continue;
            if (state == SLOT_INFLIGHT) {
                cancel_entry(s, tag_gen(tag));
                continue;
            }
            if (n == cap) {
                cap = cap ? cap * 2 : 8;
                wake = (WeirWaker *)realloc(wake, (size_t)cap * sizeof(WeirWaker));
                if (!wake) abort();
            }
            wake[n++] = (WeirWaker){i, tag_gen(tag)};
        }
    }
    free(todo);
    if (n > 1) qsort(wake, (size_t)n, sizeof(WeirWaker), waker_older);
    rt_wake();
    // Uncounted while the lock is held: a close that sees the count waits for the lock.
    __atomic_sub_fetch(&group_walks, 1, __ATOMIC_RELEASE);
    rt_leave();
    for (int64_t j = 0; j < n; j++) weir_rt_slot_wake(t, &wake[j]);
    free(wake);
}

// The completion of the device op whose continuation this thread drove last (`weir_rt_slot_drive`).
void weir_rt_slot_completion(WeirResult *out) {
    *out = (WeirResult){(uint8_t)taken.tag, taken.val};
}

// Whether the completion this thread's last drive handed over is a cancel: its continuation is
// cancelled rather than resumed with a value (the interpreter's `K::Complete` with no value). The
// answer is given once: the next perform site this thread resumes may hold no completion.
uint8_t weir_rt_slot_cancelled(void) {
    uint8_t c = taken.cancelled != 0;
    taken.cancelled = 0;
    return c;
}

// The drives inside `shield` blocks this thread is stepping a body in, `by` more from here on: a
// suspension on a handler outside one of them is shielded (`HField::Depth`).
int64_t weir_rt_shield_depth(int64_t by) {
    static _Thread_local int64_t depth;
    depth += by;
    return depth;
}

// A clause that submits device ops resumes its own continuation with `v` (tag, value): its perform
// site reads `taken`, so the value goes there, as a drive puts a completion (decision 603).
void weir_rt_slot_hand(const WeirResult *v) {
    taken = (WeirCompletion){v->tag, v->val, 0};
}

// A `Bool` completion (`op_park_timeout`'s) this thread's last drive handed over, and a clause's
// `resume` of one: one truth where `weir_rt_slot_completion` and `weir_rt_slot_hand` move a
// `WeirResult`.
uint8_t weir_rt_slot_completion_bool(void) {
    return taken.val != 0;
}

void weir_rt_slot_hand_bool(uint8_t b) {
    taken = (WeirCompletion){0, b, 0};
}

// Whether a cancel request on `rt` wins over the completion of a `sys_run_in` op that waited and is
// now enabled, on the simulator: the next `--coins` answer, asked only when one was made (the
// interpreter's `device-cancel` choice). Under the runtime lock.
static int run_in_cancel_wins(WeirSlotsRt *rt) {
    return __atomic_load_n(&rt->cancel_all, __ATOMIC_SEQ_CST) && coin_answer();
}

// Waits on the simulator until op `p`, run on the calling thread (`sys_run`, `sys_run_in` on `rt`),
// can complete (the interpreter's `waits`): an op that is not enabled until it is, or until its
// deadline, a positive TIMEOUT until its deadline alone. A deadline falls due once no thread but
// sleepers can run and no earlier one is pending (`sleep_fire`; decision 5394), which a serialised
// thread waits for having handed its run token over; off a `par` no other thread can run, so it is
// due at once, and nothing can enable an op, so one with no deadline is a deadlock. One that had
// passed when the op was tried is due at once too. Once due it moves the clock there. 1 when a
// deadline ended the wait, 0 when the op can complete, -1 when a cancel request on `rt` ended it
// first, or won over it.
static int sim_wait(const WeirPending *p, WeirSlotsRt *rt) {
    int timer = p->op == WEIR_DEV_TIMEOUT && p->x > 0;
    if (!timer && weir_rt_sim_enabled(p)) return 0;
    WeirSleep z = {timer ? NULL : p, 0, rt, 0};
    z.until = timer ? weir_rt_sim_deadline(p->x) : weir_dev_until(p->op, p->x, p->y);
    if (!timer && z.until <= weir_rt_sim_now()) return 1;
    if (par_mode) {
        block_on(WAIT_SIM, &z, 0);
        rt_wake(); // a timer its deadline held back may complete now (`slot_completes`)
    } else {
        if (!timer && sleep_ends(&z) == INT64_MAX) weir_rt_deadlock();
        while (timer_fire(sleep_ends(&z))) {}
        z.due = 1;
    }
    int enabled = !timer && weir_rt_sim_enabled(p);
    if (!enabled && !z.due) return -1;
    if (rt && run_in_cancel_wins(rt)) return -1;
    if (!enabled) {
        weir_rt_sim_clock_to(sleep_ends(&z));
        enabled = !timer && weir_rt_sim_enabled(p); // the child it waits for
    }
    return !enabled;
}

// Runs `p` on the simulator once `sim_wait` lets it, its completion in `*c`: ETIMEDOUT for a wait
// that its deadline ended. 0 when a cancel request on `rt` ended it, `*c` untouched.
static int sim_run(const WeirPending *p, WeirSlotsRt *rt, WeirCompletion *c) {
    int due = sim_wait(p, rt);
    if (due < 0) return 0;
    if (due && p->op != WEIR_DEV_TIMEOUT) *c = (WeirCompletion){.tag = 1, .val = weir_errno(ETIMEDOUT)};
    else weir_rt_sim_complete(p, 0, c);
    rt_wake(); // the access may enable a waiting op
    return 1;
}

// `sys_run` (R-Sys): the device op runs to completion on the calling strand, with nothing in
// flight. An op that is not enabled blocks the caller until it is, or until its deadline (the
// interpreter's `DeviceWait`), and a simulated sleep waits its turn (`sim_wait`). Its result (tag,
// value) goes to `out` unless the op returns Unit (`out` is NULL).
//
// Real backend (decision 394): a thread with no worker has no keys in flight, so it runs the op as
// a blocking call (`weir_dev_run`), attaches no ring and reads no runtime state, so it takes no
// lock (decision 626). A thread that owns a worker submits on its own ring and pumps
// it (decision 390). One re-entered under the lock (`rt_depth` above 0) takes a worker, so the
// lock is not held across the call; when no worker can be attached (decision 576) it makes the
// blocking call with the lock released. A serialised thread releases the run token around the
// wait: the op may wait on a sibling branch. `out` is a `WeirResult`, but NOW's and REALTIME's
// bare `Int`, so it stays untyped.
void weir_rt_sys_run(int64_t op, void *a, void *b, int64_t len, void *b2, int64_t len2, int64_t x,
                     int64_t y, void *out) {
    // NOW and REALTIME are clock reads, never a wait: the `Int` alone goes to `out`. The real
    // backends read CLOCK_MONOTONIC or CLOCK_REALTIME on the calling thread, with no lock, worker
    // or ring; the simulator its device clock, the wall clock from its epoch (`weir_rt_sim_wall`).
    if (op == WEIR_DEV_NOW || op == WEIR_DEV_REALTIME) {
        if (dev_real) {
            *(int64_t *)out = op == WEIR_DEV_NOW ? weir_dev_now() : weir_dev_realtime();
        } else {
            rt_enter();
            *(int64_t *)out = op == WEIR_DEV_NOW ? weir_rt_sim_now() : weir_rt_sim_wall();
            rt_leave();
        }
        return;
    }
    // GETRANDOM fills all of `b` and answers Unit, never a wait either. The real backends call
    // getrandom(2) on the calling thread, with no lock, worker or ring; it fails only outside
    // its contract (a kernel without it, a bad address), which no program can handle, so a
    // failure halts.
    if (op == WEIR_DEV_GETRANDOM) {
        if (dev_real) {
            if (weir_dev_getrandom(b, (uint64_t)len) != 0) {
                rt_halt("the device's entropy could not be read (getrandom)");
            }
        } else {
            rt_enter();
            weir_rt_sim_entropy((uint8_t *)b, (uint64_t)len);
            rt_leave();
        }
        return;
    }
    WeirPending p = {op, a, b, len, b2, len2, x, y};
    if (dev_real) {
        fd_sync_seen(&p);
        int64_t ok = 0, val = 0;
        if (dev_w < 0 && rt_depth == 0) {
            WeirDevOp dop = dev_op_of(&p);
            out_flush();
            if (serial_me) {
                rt_enter();
                serial_kernel_enter();
                rt_leave();
            }
            ok = weir_dev_run(&dop, &val);
            if (serial_me) {
                rt_enter();
                serial_kernel_leave();
                rt_leave();
            }
        } else {
            rt_enter();
            if (serial_me) serial_kernel_enter();
            if (dev_me() == 0) {
                // The caller's worker runs the op and reaps it: a thread blocked in the kernel
                // cannot reap another thread's keys (decision 390).
                WeirSysRes r = {0, 0, 0};
                dev_submit_op(&p, dev_key_new(NULL, 0, &r));
                while (!r.done) dev_pump(INT64_MAX);
                ok = r.tag == 0;
                val = r.val;
            } else {
                ok = dev_run_unlocked(&p, &val);
            }
            if (serial_me) serial_kernel_leave();
            rt_leave();
        }
        fd_sync_done(&p, ok, val);
        if (out) *(WeirResult *)out = result_of(ok, val);
        return;
    }
    rt_enter();
    WeirCompletion c = {0, 0, 0};
    sim_run(&p, NULL, &c);
    rt_leave();
    if (out) *(WeirResult *)out = (WeirResult){(uint8_t)c.tag, c.val};
}

// `sys_try` (R-Sys clause 5): one attempt at a RECV, SEND or ACCEPT on the calling strand. 1 when
// it completed, its result (tag, value) in `out`; 0 when it would block, whatever its deadline,
// `out` untouched. Sim: it completes iff `weir_rt_sim_enabled`. Real (decision 603): the
// non-blocking syscall on this thread, with no runtime lock, worker or ring; EAGAIN answers 0.
uint8_t weir_rt_sys_try(int64_t op, void *a, void *b, int64_t len, void *b2, int64_t len2,
                        int64_t x, int64_t y, WeirResult *out) {
    // A child's receive reads its deadline, which one attempt does not have.
    WeirPending p = {op, a, b, len, b2, len2, op == WEIR_DEV_RECV ? INT64_MAX : x, y};
    if (dev_real) {
        WeirDevOp dop = dev_op_of(&p);
        int64_t val = 0;
        int r = weir_dev_try(&dop, &val);
        if (r == 0) return 0;
        *out = result_of(r > 0, val);
        return 1;
    }
    rt_enter();
    if (!weir_rt_sim_enabled(&p)) {
        rt_leave();
        return 0;
    }
    WeirCompletion c;
    weir_rt_sim_complete(&p, 0, &c);
    rt_wake(); // the access may enable a waiting op
    rt_leave();
    *out = (WeirResult){(uint8_t)c.tag, c.val};
    return 1;
}

// `sys_run_in` (R-Sys clause 7): `sys_run` as an entry of table `t` for the call's duration. 1 when
// the op ran, its result (tag, value) in `out` unless it returns Unit (`out` NULL); 0 when a
// cancel request on `t` won, `out` untouched. On a table `slot_cancel_all` has run on it answers 0
// at once. A completion ready when the request arrives wins on the real device: the op is tried
// once more after the request. On the simulated one the `--coins` path picks
// (`run_in_cancel_wins`), the completion by default, and a deadline that falls due is such a
// completion (`sim_wait`).
//
// Real backend: a thread with no worker runs the op as a blocking call that also polls the
// table's cancel eventfd (`weir_dev_run_in`), made at the first call and written by
// `slot_cancel_all`, with no runtime lock: the request is published before the descriptor is
// read, and the descriptor before the request is read, so one side sees the other. A thread
// that owns a worker submits on its ring as `sys_run` does and waits as a `WAIT_RUN_IN` waiter,
// which the request's `rt_wake` wakes; it then cancels the key and waits for its completion.
uint8_t weir_rt_sys_run_in(WeirSlots *t, int64_t op, void *a, void *b, int64_t len, void *b2,
                           int64_t len2, int64_t x, int64_t y, WeirResult *out) {
    WeirSlotsRt *rt = rt_of(t);
    WeirPending p = {op, a, b, len, b2, len2, x, y};
    int64_t ok = 0, val = 0;
    __atomic_add_fetch(&rt->blocking, 1, __ATOMIC_SEQ_CST);
    if (dev_real) {
        fd_sync_seen(&p);
        int64_t fd1 = __atomic_load_n(&rt->cancel_fd1, __ATOMIC_SEQ_CST);
        if (!fd1) {
            int fd = weir_dev_cancel_fd();
            if (fd < 0) rt_halt("a `sys_run_in` cancel descriptor could not be made");
            int64_t none = 0;
            if (__atomic_compare_exchange_n(&rt->cancel_fd1, &none, (int64_t)fd + 1, 0,
                                            __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
                fd1 = (int64_t)fd + 1;
            } else {
                weir_dev_cancel_fd_close(fd);
                fd1 = none;
            }
        }
        int run = !__atomic_load_n(&rt->cancel_all, __ATOMIC_SEQ_CST);
        if (run && dev_w < 0 && rt_depth == 0) {
            WeirDevOp dop = dev_op_of(&p);
            out_flush();
            if (serial_me) {
                rt_enter();
                serial_kernel_enter();
                rt_leave();
            }
            int r = weir_dev_run_in(&dop, &val, (int)fd1 - 1);
            if (serial_me) {
                rt_enter();
                serial_kernel_leave();
                rt_leave();
            }
            run = r >= 0;
            ok = r == 1;
        } else if (run) {
            rt_enter();
            if (dev_me() == 0) {
                WeirSysRes res = {0, 0, 0};
                int64_t key = dev_key_new(NULL, 0, &res);
                dev_submit_op(&p, key);
                WeirRunIn in = {&res, rt};
                block_on(WAIT_RUN_IN, &in, 0);
                int asked = !res.done;
                if (asked) {
                    DevWorker *dw = &dev_workers[dev_w];
                    pthread_mutex_lock(&dw->lock);
                    dev_issue_cancel(dev_w, key);
                    pthread_mutex_unlock(&dw->lock);
                    if (serial_me) serial_kernel_enter();
                    while (!res.done) dev_pump(INT64_MAX);
                    if (serial_me) serial_kernel_leave();
                }
                run = !(asked && res.tag != 0 && res.val == ECANCELED);
                ok = res.tag == 0;
                val = res.val;
            } else {
                // No worker could be attached (decision 576): the blocking call, lock released.
                WeirDevOp dop = dev_op_of(&p);
                if (serial_me) serial_kernel_enter();
                out_flush_locked();
                pthread_mutex_unlock(&rt_lock);
                int r = weir_dev_run_in(&dop, &val, (int)fd1 - 1);
                pthread_mutex_lock(&rt_lock);
                if (serial_me) serial_kernel_leave();
                run = r >= 0;
                ok = r == 1;
            }
            rt_leave();
        }
        __atomic_sub_fetch(&rt->blocking, 1, __ATOMIC_SEQ_CST);
        if (run) fd_sync_done(&p, ok, val);
        if (run && out) *out = result_of(ok, val);
        return (uint8_t)run;
    }
    rt_enter();
    WeirCompletion c = {0, 0, 0};
    int run = !__atomic_load_n(&rt->cancel_all, __ATOMIC_SEQ_CST) && sim_run(&p, rt, &c);
    __atomic_sub_fetch(&rt->blocking, 1, __ATOMIC_SEQ_CST);
    rt_leave();
    if (run && out) *out = (WeirResult){(uint8_t)c.tag, c.val};
    return (uint8_t)run;
}

// On a threaded `par`, the count read with this thread's last `slot_next` answer of "none", if
// that answer is not yet consumed (`none_inflight`): the two reads are one view of the table.
// Serialised threads share a table's one shard, so the answer is the one its own thread gave.
int64_t weir_rt_slot_inflight(WeirSlots *t) {
    WeirSlotsRt *rt = rt_of(t);
    if (par_mode) {
        WeirShard *me = my_shard(rt);
        int64_t n = me->none_inflight;
        if (n >= 0 && me->none_by == serial_me) {
            me->none_inflight = -1;
            return n;
        }
    }
    return __atomic_load_n(&rt->inflight, __ATOMIC_SEQ_CST);
}
#endif

#define STARVED "deadlock: the system refused a thread"

// No thread can go on: the interpreter's `inconclusive deadlock`. It says so where a branch without
// a thread might have let one.
__attribute__((noreturn))
void weir_rt_deadlock(void) {
#if !defined(WEIR_RT_SCHED)
    if (__atomic_load_n(&par_missing, __ATOMIC_SEQ_CST)) exit_inconclusive(STARVED);
#endif
    exit_inconclusive("deadlock");
}

// A `Mutex`'s lock word (decision 626): 0 when free, else the holding strand's id + 1
// shifted left once, with bit 0 (`LOCK_PARKED`) set while a thread may be parked on it. Taking a
// free word is one compare-and-swap and releasing one nobody waits on one exchange, both on the
// word alone: two threads on two mutexes share nothing. A thread that finds the word held spins
// briefly, then parks in `block_on` under the runtime lock, where the deadlock check sees it and
// a thread that owns a device worker keeps pumping it; it sets `LOCK_PARKED` first, so the holder's
// release takes the runtime lock and wakes one parked thread.

#if defined(WEIR_RT_SCHED)
void weir_rt_lock_park(int64_t *word);
void weir_rt_wake_waiter(void *w);
void rt_lock_park(int64_t *word) { weir_rt_lock_park(word); }
void rt_waiter_wake(void *w) { weir_rt_wake_waiter(w); }
void rt_deadlock(void) { weir_rt_deadlock(); }
void rt_starved(void) { exit_inconclusive(STARVED); }
void rt_threads_limit(void) { exit_inconclusive("threads limit exhausted"); }
void rt_out_flush(void) { out_flush(); }
uint8_t rt_coin(void) { return coin_answer(); }
#elif defined(WEIR_RT_LOCK)
void rt_lock_park(int64_t *word) { block_on(WAIT_LOCK, word, 0); }
void rt_waiter_wake(const WeirWaiter *w) { waiter_wake((WeirWaiter *)w); }
void rt_deadlock(void) { weir_rt_deadlock(); }
#else
// Re-reads of a held word before parking: a critical section of a few hundred cycles ends within
// them, so a short hand-off costs no system call.
enum { LOCK_SPIN = 128 };

static inline int lock_try(int64_t *word, int64_t want) {
    int64_t free_word = 0;
    return __atomic_compare_exchange_n(word, &free_word, want, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED);
}

// Under the runtime lock: whether a thread other than this one is parked on `word`.
static int lock_parked_others(const int64_t *word) {
    for (WeirWaiter *w = *lock_bucket(word); w; w = w->snext) {
        if (w->p == word && w != my_waiter) return 1;
    }
    return 0;
}

__attribute__((noinline)) static void lock_contended(int64_t *word, int64_t mine) {
    // Same-strand re-entry, or a held word off a threaded `par`: no other thread can release it, a
    // branch without one of its own included.
    if (__atomic_load_n(word, __ATOMIC_RELAXED) >> 1 == mine >> 1 || !par_mode) exit_inconclusive("deadlock");
    for (int i = 0; i < LOCK_SPIN; i++) {
        cpu_relax();
        if (__atomic_load_n(word, __ATOMIC_RELAXED) == 0 && lock_try(word, mine)) return;
    }
    rt_enter();
    for (;;) {
        int64_t w = __atomic_load_n(word, __ATOMIC_RELAXED);
        if (w == 0) {
            // Taken with the bit kept while others stay parked, so this release wakes the next.
            if (lock_try(word, mine | (lock_parked_others(word) ? LOCK_PARKED : 0))) break;
        } else if ((w & LOCK_PARKED) ||
                   __atomic_compare_exchange_n(word, &w, w | LOCK_PARKED, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            // Returns once the word is free or its bit is gone (a release, then a barging take).
            block_on(WAIT_LOCK, word, 0);
        }
    }
    rt_leave();
}

void weir_rt_lock_acquire(int64_t *word) {
    int64_t mine = (cur_thread + 1) << 1;
    if (__builtin_expect(lock_try(word, mine), 1)) return;
    lock_contended(word, mine);
}

// Wakes one thread parked on `word`; a woken thread takes the word or parks again.
__attribute__((noinline)) static void lock_wake(const int64_t *word) {
    rt_enter();
    for (WeirWaiter *w = *lock_bucket(word); w; w = w->snext) {
        if (w->p == word) {
            waiter_wake(w);
            break;
        }
    }
    rt_leave();
}

void weir_rt_lock_release(int64_t *word) {
    if (__builtin_expect(__atomic_exchange_n(word, 0, __ATOMIC_RELEASE) & LOCK_PARKED, 0)) lock_wake(word);
}
#endif

#if !defined(WEIR_RT_SCHED)
// A frame driven from several threads keeps its comm fields per thread (a suspension and the
// drive handling it run on one thread): a started branch's copies, by frame pointer.
typedef struct WeirComm {
    void *frame;
    void *copy;
    struct WeirComm *next;
} WeirComm;

static _Thread_local WeirComm *comms = NULL;
#endif
// The calling thread's last (frame, comm area) pair, which the lowering tests inline and stores on
// a miss (`llvm.rs` `COMM_FAST`); cleared when a branch's copies are freed.
_Thread_local void *weir_rt_comm_key = NULL;
_Thread_local void *weir_rt_comm_val = NULL;
#if !defined(WEIR_RT_SCHED)

// The calling thread's copy of `frame`'s comm area (`size` bytes, at the frame's offsets, aligned
// to `align`, the frame's layout's: at least 8, up to 4096 with `align(N)`): the frame itself on
// the thread that owns it.
void *weir_rt_comm(void *frame, int64_t size, int64_t align) {
    void *copy = frame;
    if (par_spawned) {
        WeirComm *c = comms;
        while (c && c->frame != frame) c = c->next;
        if (!c) {
            // Plain `posix_memalign`: harness state, not a program allocation, freed when the
            // branch ends; aligned as the frame is (decisions 3873, 3877).
            c = (WeirComm *)malloc(sizeof(WeirComm));
            size_t bytes = size > 0 ? (size_t)size : 8;
            void *fresh = harness_alloc_aligned(bytes, align > MALLOC_ALIGN ? (size_t)align : MALLOC_ALIGN);
            if (!c || !fresh) abort();
            memset(fresh, 0, bytes);
            c->frame = frame;
            c->copy = fresh;
            c->next = comms;
            comms = c;
        }
        copy = c->copy;
    }
    return copy;
}
#endif

// Stack overflow: emitted code probes each frame a page at a time, so it faults in a stack's guard.
// Off under ThreadSanitizer, which reports faults itself: a fault inside its runtime hung with this on.
#define STACK_GUARD (!__has_feature(thread_sanitizer))
#define ALT_STACK_BYTES ((size_t)64 << 10)
#if defined(WEIR_RT_REPORT)
uint8_t rt_guards(void) { return STACK_GUARD; }
#else
static _Thread_local uintptr_t guard_lo = 0, guard_hi = 0;
#if !defined(__APPLE__)
// Linux's gap below the main thread's stack (`stack_guard_gap`, 256 pages of 4 KiB).
#define MAIN_GUARD_BYTES ((uintptr_t)1 << 20)
// Set on the main thread, whose guard is read when it first faults (`guard_read_main`), not at
// start: reading it (pthread_getattr_np, `/proc/self/maps`) cost every program ten syscalls, six
// allocations and seven page faults, about 50 µs (bench/startup).
static _Thread_local int guard_main = 0;
// An address in the main thread's stack mapping: `stack_guard_init`'s frame.
static uintptr_t main_stack_at = 0;

static void guard_set_main(uintptr_t lo) {
    guard_lo = lo - MAIN_GUARD_BYTES;
    guard_hi = lo + MAIN_GUARD_BYTES;
}
#endif

// Whether `si` reports a fault the kernel raised, whose `si_addr` is an address: `si_code` above
// 0 on Linux, where a sent signal's is 0 or below; Darwin numbers a sent one's from `SI_USER`
// (0x10001) up.
static int fault_raised(const siginfo_t *si) {
#if defined(__APPLE__)
    return si->si_code > 0 && si->si_code < SI_USER;
#else
    return si->si_code > 0;
#endif
}

#if !defined(__APPLE__)
static uintptr_t hex_digit(char c) { return (uintptr_t)(c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10); }

// The end of the main thread's stack mapping, with no syscall and no descriptor: the kernel
// copies the executable's name (`AT_EXECFN`) to the top of the new stack, above the arguments
// and environment, so the page boundary above it is the mapping's end. 0 when the auxiliary
// vector has no name. `getauxval` and `strlen` only read memory, so `on_fault` may call it.
static uintptr_t main_stack_end(void) {
    uintptr_t name = (uintptr_t)getauxval(AT_EXECFN), page = (uintptr_t)getauxval(AT_PAGESZ);
    return name && page ? (name + strlen((const char *)name) + page) & ~(page - 1) : 0;
}

// The main thread's guard, `MAIN_GUARD_BYTES` either side of the lowest address its stack may
// grow to: its mapping's end less the stack limit, or the end of the mapping below when that is
// higher, as pthread_getattr_np answers for the main thread. `/proc/self/maps` shows a mapping
// below; when it cannot be opened (no free descriptor, `/proc` gone) the guard is
// `main_stack_end()` less a finite limit, and an unlimited stack stays unarmed.
// Async-signal-safe (`open`, `read`, `close`, `getrlimit`; a 512-byte buffer), so `on_fault`
// calls it.
static void guard_read_main(void) {
    struct rlimit rl;
    if (getrlimit(RLIMIT_STACK, &rl) != 0) return;
    int limited = rl.rlim_cur != RLIM_INFINITY;
    int fd = open("/proc/self/maps", O_RDONLY | O_CLOEXEC);
    if (fd >= 0) {
        char buf[512];
        uintptr_t from = 0, to = 0, below = 0;
        int field = 0; // 0: the line's first address, 1: its end, 2: the rest of the line
        ssize_t n;
        while ((n = read(fd, buf, sizeof buf)) > 0) {
            for (ssize_t i = 0; i < n; i++) {
                char c = buf[i];
                if (c == '\n') {
                    if (from <= main_stack_at && main_stack_at < to) {
                        close(fd);
                        guard_set_main(limited && rl.rlim_cur < to - below ? to - rl.rlim_cur : below);
                        return;
                    }
                    below = to;
                    from = to = 0;
                    field = 0;
                } else if (field == 0) {
                    if (c == '-') field = 1;
                    else from = from << 4 | hex_digit(c);
                } else if (field == 1) {
                    if (c == ' ') field = 2;
                    else to = to << 4 | hex_digit(c);
                }
            }
        }
        close(fd);
    }
    uintptr_t end = main_stack_end();
    if (limited && end > rl.rlim_cur) guard_set_main(end - rl.rlim_cur);
}
#endif

// SIGSEGV and SIGBUS, on the alternate stack: async-signal-safe calls only, so no stdio and no lock.
static void on_fault(int sig, siginfo_t *si, void *ctx) {
    (void)ctx;
    uintptr_t at = (uintptr_t)si->si_addr;
    // `si_addr` is an address only in a fault the kernel raised (`fault_raised`).
    int raised = fault_raised(si);
    // A truncated file's page under a mapping whose lease the kernel broke (rt_dev.c `fs_map`).
    if (sig == SIGBUS && raised && weir_dev_map_fault(si->si_addr)) return;
#if !defined(__APPLE__)
    if (raised && guard_main && guard_lo == guard_hi) guard_read_main();
#endif
    // A thread overflowing while another halts (or overflows) pauses until that one's `_exit`.
    if (raised && at >= guard_lo && at < guard_hi) halt_now(c_text("stack overflow"));
    // Any other fault takes the default action when its instruction runs again; a sent signal has none.
    signal(sig, SIG_DFL);
    if (!raised) raise(sig);
}

// Makes `alt` (`ALT_STACK_BYTES`) the calling thread's alternate signal stack.
static void stack_alt(void *alt) {
    stack_t ss = {.ss_sp = alt, .ss_size = ALT_STACK_BYTES, .ss_flags = 0};
    sigaltstack(&ss, NULL);
}

// Arms a started thread: its alternate stack `alt`, and its guard, mapped below its stack's `lo`.
static void stack_guard_arm(void *alt, void *lo) {
    if (!STACK_GUARD) return;
    stack_alt(alt);
#if defined(__APPLE__)
    // Darwin reports the high end. Resolve both bounds before a fault, outside the handler.
    (void)lo;
    pthread_t me = pthread_self();
    guard_hi = (uintptr_t)pthread_get_stackaddr_np(me) - pthread_get_stacksize_np(me);
    guard_lo = guard_hi - (uintptr_t)getpagesize();
#else
    guard_hi = (uintptr_t)lo;
    guard_lo = guard_hi - (uintptr_t)getpagesize();
#endif
}

// The guard is that of the stack this thread goes on to; `was` is that of the one it was on, none yet
// for the main thread's until it faults.
static void stack_guard_move(uintptr_t lo, uintptr_t hi, uintptr_t was[2]) {
    uintptr_t old[2] = {guard_lo, guard_hi};
    guard_lo = lo;
    guard_hi = hi;
    was[0] = old[0];
    was[1] = old[1];
}

// Linux defers the main thread's guard discovery until the first fault.
static void stack_guard_init(void) {
    if (!STACK_GUARD) return;
    static char alt[ALT_STACK_BYTES];
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_fault;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
#if defined(__APPLE__)
    stack_guard_arm(alt, NULL);
#else
    stack_alt(alt);
    main_stack_at = (uintptr_t)__builtin_frame_address(0);
    guard_main = 1;
#endif
}

#endif

// A thread of a `par`, kept past its stack and its alternate one.
typedef struct WeirThread {
    pthread_t id;
    void (*run)(void *);
    void *with;
    void *lo; // its stack's lowest address
    size_t size;
} WeirThread;

// The stack of a thread started from here on (`Threads.stack_size`); 0: `STACK_BYTES`.
static uint64_t stack_asked = 0;

// The size of the stack this thread runs on, 0 until it is asked for on the first one.
static _Thread_local size_t stack_has = 0;

// Deep step chains: a resumed task runs on the branch's own stack. No stack is less than
// `STACK_LEAST`: what the runtime and std call runs there too.
enum { STACK_BYTES = 8 << 20, STACK_LEAST = 256 << 10 };

// The bytes a program asked for, of whole pages. Half of all addresses is more than a process can map,
// and refuses every thread.
static size_t stack_bytes(void) {
    const uint64_t page = (uint64_t)getpagesize();
    uint64_t asked = __atomic_load_n(&stack_asked, __ATOMIC_RELAXED);
    if (!asked) return STACK_BYTES;
    if (asked < STACK_LEAST) asked = STACK_LEAST;
    if (asked > PTRDIFF_MAX / 2) asked = PTRDIFF_MAX / 2;
    return (size_t)((asked + page - 1) / page * page);
}

#if !defined(__APPLE__)
static int tls_of(struct dl_phdr_info *o, size_t size, void *sum) {
    (void)size;
    for (int i = 0; i < o->dlpi_phnum; i++) {
        if (o->dlpi_phdr[i].p_type == PT_TLS) *(size_t *)sum += o->dlpi_phdr[i].p_memsz + o->dlpi_phdr[i].p_align;
    }
    return 0;
}

// What glibc takes of a stack it is given: its own record of the thread and every library's
// thread-local variables, counted once, and 16 KiB for what it keeps free for more of them.
static size_t stack_extra(void) {
    static size_t known = 0; // atomic
    size_t n = __atomic_load_n(&known, __ATOMIC_RELAXED);
    if (n) return n;
    dl_iterate_phdr(tls_of, &n);
    size_t page = (size_t)getpagesize();
    n = (n + (16 << 10) + page - 1) / page * page;
    __atomic_store_n(&known, n, __ATOMIC_RELAXED);
    return n;
}
#endif

static void *thread_main(void *arg) {
    WeirThread *t = (WeirThread *)arg;
    // The alternate stack lies past this one, which nothing of the thread's own reaches.
    stack_guard_arm((char *)t - ALT_STACK_BYTES, t->lo);
    stack_has = t->size;
    t->run(t->with);
    return NULL;
}

#if defined(__APPLE__)
// The system maps the stack; the block is the alternate one's and the record's.
static WeirThread *thread_room(size_t size) {
    char *at = (char *)malloc(ALT_STACK_BYTES + sizeof(WeirThread));
    if (!at) return NULL;
    WeirThread *t = (WeirThread *)(at + ALT_STACK_BYTES);
    t->lo = NULL;
    t->size = size;
    return t;
}
static void thread_give_back(WeirThread *t) { free((char *)t - ALT_STACK_BYTES); }
#else
// Each stack is mapped here, a page below it that no access is allowed to, and above it the alternate
// one and a page for its `WeirThread`: glibc (2.44) keeps the stack of a thread the kernel refused for
// good, and a program goes on after one. Mappings of threads that are over are kept for the threads to
// come, the last given back the first taken: to make one anew costs the kernel more than to start the
// thread. The first `SPARES_DEEP` keep what their threads wrote, or the last `STACK_WARM` bytes of it where
// more than the size nobody asked was asked for; of the others stay the last `STACK_SHALLOW` bytes, which a
// thread that did little has touched.
enum { SPARES = 64, SPARES_DEEP = 8, STACK_WARM = 1 << 20, STACK_SHALLOW = 32 << 10, STACK_KEPT = 255 << 20 };
static WeirThread *thread_spares[SPARES];
static int thread_nspares = 0; // atomic
// 1 while a thread changes those (atomic). None waits for it: another maps, or gives back.
static int thread_spares_held = 0;
static int thread_is_kept(size_t size) { return size <= STACK_KEPT; }

static size_t thread_whole(size_t size) { return size + ALT_STACK_BYTES + 2 * (size_t)getpagesize(); }

static void thread_unmap(WeirThread *t) {
    munmap((char *)t->lo - getpagesize(), thread_whole(t->size));
}

// The last spare, taken, or null.
static WeirThread *thread_spare(void) {
    if (!__atomic_load_n(&thread_nspares, __ATOMIC_RELAXED)) return NULL;
    if (__atomic_exchange_n(&thread_spares_held, 1, __ATOMIC_ACQUIRE)) return NULL;
    int n = thread_nspares;
    WeirThread *t = n ? thread_spares[n - 1] : NULL;
    if (t) __atomic_store_n(&thread_nspares, n - 1, __ATOMIC_RELAXED);
    __atomic_store_n(&thread_spares_held, 0, __ATOMIC_RELEASE);
    return t;
}

static WeirThread *thread_room(size_t size) {
    for (WeirThread *t; thread_is_kept(size) && (t = thread_spare());) {
        if (t->size == size) return t;
        thread_unmap(t); // of a size asked for before
    }
    size_t page = (size_t)getpagesize();
    char *at = (char *)mmap(NULL, thread_whole(size), PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_STACK, -1, 0);
    if (at == (char *)MAP_FAILED) return NULL;
    if (mprotect(at, page, PROT_NONE) != 0) {
        munmap(at, thread_whole(size));
        return NULL;
    }
    WeirThread *t = (WeirThread *)(at + page + size + ALT_STACK_BYTES);
    t->lo = at + page;
    t->size = size;
    return t;
}

static void thread_give_back(WeirThread *t) {
    int n = __atomic_load_n(&thread_nspares, __ATOMIC_RELAXED);
    if (thread_is_kept(t->size) && n < SPARES) {
        size_t stays = n >= SPARES_DEEP ? STACK_SHALLOW : t->size > STACK_BYTES + (1 << 20) ? STACK_WARM : t->size;
        if (stays < t->size) madvise(t->lo, t->size - stays, MADV_DONTNEED);
        if (!__atomic_exchange_n(&thread_spares_held, 1, __ATOMIC_ACQUIRE)) {
            n = thread_nspares;
            if (n < SPARES) {
                thread_spares[n] = t;
                __atomic_store_n(&thread_nspares, n + 1, __ATOMIC_RELAXED);
            }
            __atomic_store_n(&thread_spares_held, 0, __ATOMIC_RELEASE);
            if (n < SPARES) return;
        }
    }
    thread_unmap(t);
}
#endif

// The size a thread's mapping has for its stack.
static size_t thread_size(void) {
#if defined(__APPLE__)
    return stack_bytes();
#else
    return stack_bytes() + (__atomic_load_n(&stack_asked, __ATOMIC_RELAXED) ? stack_extra() : 0);
#endif
}

#if !defined(__APPLE__) && (defined(__x86_64__) || defined(__aarch64__))
// Calls `run(with)` on the stack that ends at `top`.
__attribute__((naked, noinline)) static void stack_call(void *top, void (*run)(void *), void *with) {
#if defined(__x86_64__)
    __asm__("push %rbp\n\tmov %rsp, %rbp\n\tmov %rdi, %rsp\n\tmov %rdx, %rdi\n\tcall *%rsi\n\t"
            "mov %rbp, %rsp\n\tpop %rbp\n\tret");
#else
    __asm__("stp x29, x30, [sp, #-16]!\n\tmov x29, sp\n\tmov sp, x0\n\tmov x0, x2\n\tblr x1\n\t"
            "mov sp, x29\n\tldp x29, x30, [sp], #16\n\tret");
#endif
}

// Where the program asked for a larger stack than this thread has, calls `run(with)` on one of that
// size, on this thread: 1. 0, and no call, where it has as much or the system has no room.
static int stack_grown(void (*run)(void *), void *with) {
    if (!__atomic_load_n(&stack_asked, __ATOMIC_RELAXED)) return 0;
    if (!stack_has) {
        struct rlimit rl;
        int limited = getrlimit(RLIMIT_STACK, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY;
        stack_has = limited ? (size_t)rl.rlim_cur : SIZE_MAX;
    }
    size_t had = stack_has;
    if (stack_bytes() <= had) return 0;
    WeirThread *t = thread_room(thread_size());
    if (!t) return 0;
    uintptr_t guard[2];
    stack_guard_move((uintptr_t)t->lo - (uintptr_t)getpagesize(), (uintptr_t)t->lo, guard);
    stack_has = t->size;
    stack_call((char *)t->lo + t->size, run, with);
    stack_has = had;
    stack_guard_move(guard[0], guard[1], guard);
    thread_give_back(t);
    return 1;
}
#else
static int stack_grown(void (*run)(void *), void *with) {
    (void)run;
    (void)with;
    return 0;
}
#endif

// Starts a thread that runs `run(with)`: 0, or the errno for which there is none to have.
static int thread_start(WeirThread **to, void (*run)(void *), void *with) {
    WeirThread *t = thread_room(thread_size());
    if (!t) return ENOMEM;
    t->run = run;
    t->with = with;
    pthread_attr_t attr;
    pthread_attr_init(&attr);
#if defined(__APPLE__)
    int e = pthread_attr_setstacksize(&attr, t->size);
#else
    int e = pthread_attr_setstack(&attr, t->lo, t->size);
#endif
    if (e == 0) e = pthread_create(&t->id, &attr, thread_main, t);
    pthread_attr_destroy(&attr);
    if (e != 0) {
        thread_give_back(t);
        return e;
    }
    *to = t;
    return 0;
}

static void thread_join(WeirThread *t) {
    pthread_join(t->id, NULL);
    thread_give_back(t);
}

#if defined(WEIR_RT_SCHED)
// The threads of a `par`, whose branches rt/threads.weir runs.
void weir_rt_branch(void *b);

int64_t rt_thread_start(void *b) {
    WeirThread *t;
    int e = thread_start(&t, weir_rt_branch, b);
    return e == 0 ? (int64_t)(uintptr_t)t : -e;
}

void rt_thread_join(uint64_t t) { thread_join((WeirThread *)(uintptr_t)t); }

// As `dev_drain_apply` has it below.
RT_SHARED int64_t stress_drain_us = 0;

// As `thread_for` has it below.
RT_SHARED int64_t stress_threads = 0;

void rt_stress_pause(void) {
    if (stress_drain_us > 0) usleep((useconds_t)stress_drain_us);
}
#else
// A `par` site's branch wrapper (`par.N` in the lowering): branch `index` on `env`, started
// (`first`) or stepped in `frame` (null: one call), its unwind to `*unw`; 1 while it waits. The
// emitter defines it `signext i8` (`FnRoles::PAR_BRANCH`), as Apple's arm64 caller expects.
typedef int8_t (*WeirBranchFn)(void *env, int64_t index, void *frame, uint8_t first, void **unw);

typedef struct WeirBranch {
    WeirBranchFn branch;
    void *env;
    void *frame;
    int64_t index;
    int64_t id;
    void *unw;
    int64_t *done;
    WeirSerial *serial; // its thread's run-token record under `--sequential-par`, else null
    uint8_t kept_off;   // `sim_kept_off` of the thread that starts it
    WeirCrew *crew;     // what it is one of the workers of, or null
} WeirBranch;

// One branch to completion on this thread: a step never suspends, as `slot_next` blocks.
static void run_branch(WeirBranch *b) {
    if (b->frame) {
        b->branch(b->env, b->index, b->frame, 1, &b->unw);
        while (b->branch(b->env, b->index, b->frame, 0, &b->unw)) {
            rt_halt("par branch suspended in threaded mode");
        }
    } else {
        b->branch(b->env, b->index, NULL, 1, &b->unw);
    }
}

// Test-only (`WEIR_RT=--stress-threads <n>`): one more than the threads branches may have at once, 0
// for as many as the system gives; and how many they have, counted only then.
static int64_t stress_threads = 0;
static int64_t stress_started = 0;

static void comms_drop(void) {
    while (comms) {
        WeirComm *c = comms;
        comms = c->next;
        free(c->copy);
        free(c);
    }
    weir_rt_comm_key = NULL;
    weir_rt_comm_val = NULL;
}

// A branch without a thread of its own, on the caller: with its number, and copies of its own of what
// the frames several threads drive keep for each, as a thread's own begin. Else it would be taken for a
// part of the task the caller runs (`slot_group_cancelled`).
static void run_missing(WeirBranch *b) {
    int64_t number = cur_thread;
    int spawned = par_spawned;
    WeirComm *kept = comms;
    __atomic_sub_fetch(&par_missing, 1, __ATOMIC_SEQ_CST);
    cur_thread = b->id;
    par_spawned = 1;
    comms = NULL;
    weir_rt_comm_key = NULL;
    weir_rt_comm_val = NULL;
    run_branch(b);
    comms_drop();
    comms = kept;
    par_spawned = spawned;
    cur_thread = number;
}

static void branch_thread(void *arg) {
    WeirBranch *b = (WeirBranch *)arg;
    WeirProgress progress = {0, NULL};
    crew_me = b->crew;
    if (crew_me) weir_dev_resemble(&crew_me->looks);
    rt_enter();
    progress.next = progress_list;
    progress_list = &progress;
    if (b->serial) {
        serial_me = b->serial;
        serial_take();
    }
    rt_leave();
    my_progress = &progress;
    cur_thread = b->id;
    par_mode = 1;
    par_spawned = 1;
    sim_kept_off = b->kept_off;
    run_branch(b);
    comms_drop();
    rt_enter();
    if (dev_w >= 0) {
        // Its ops may wait on a sibling: a serialised thread lets the others run meanwhile.
        if (serial_me && dev_workers[dev_w].nlive > 0) serial_kernel_enter();
        while (dev_workers[dev_w].nlive > 0) dev_pump(INT64_MAX); // its ops finish before the join
        dev_release_me();
    }
    shards_release();
    WeirProgress **at = &progress_list;
    while (*at != &progress) at = &(*at)->next;
    *at = progress.next;
    progress_retired += progress.n;
    live_threads--;
    if (stress_threads) __atomic_sub_fetch(&stress_started, 1, __ATOMIC_SEQ_CST);
    ++*b->done;
    if (serial_me) {
        serial_unlink(serial_me);
        if (serial_token == serial_me) serial_pass();
        serial_me = NULL;
    } else if (!dev_real) {
        deadlock_check(); // the last thread running ending: a sleep falls due, or none can go on
    }
    if (dev_real) starved_check();
    rt_wake();
    rt_leave();
}

// The descriptor table (decision 14280). A process starts with the table its parent's highest open
// descriptor sized (fs/file.c `dup_fd`: 64 slots from most launchers, 256 under bash), and Linux
// grows a table another thread shares only after an RCU grace period (`expand_fdtable`'s
// `synchronize_rcu()` under `files->count > 1`, Linux 6.12 and 7.4-rc6), milliseconds in which
// every thread that opens waits. Grown while no other thread shares it, it waits for nothing; but a
// table past the 64 slots `files_struct` embeds costs threads that open and close at a high rate
// about 1-4% CPU, so it is grown only where it is likely to be crossed. The assumption: a thread
// of a short-lived I/O program holds about 5 descriptors at its peak (measured on wgrep's walk of
// the Linux tree: below 14 threads `--files` rarely crossed 64, and where `fn ` did, the grown
// table cost more CPU than the stalls), so a `par` of FDS_THREADS threads or more grows it,
// FDS_PER_THREAD slots a thread.
enum { FDS_THREADS = 14, FDS_PER_THREAD = 8, FDS_MOST = 1024 };

#if defined(__APPLE__)
// Darwin grows its table under the process's descriptor lock with no grace period to wait: there
// is nothing to grow ahead.
static void fds_reserve(int64_t n) { (void)n; }
#else
// The slots grown to so far (64: none). Read and written only by a thread that no other shares the
// table with, so only one at a time.
static uint64_t fds_reserved = 64;

// Before a `par` of `n` threads starts them, when FDS_THREADS or more and no other thread shares the
// table: the table grown to the power of two covering FDS_PER_THREAD * n slots, at most min(soft
// RLIMIT_NOFILE, FDS_MOST), unless it was grown that far already, by a close-on-exec duplicate of
// an eventfd made for it, past the last slot wanted; both are closed before the threads start, and
// a call that fails leaves the table as it was. A table another thread shares is left as it is:
// growing it now would wait the grace period the growth is there to avoid.
static void fds_reserve(int64_t n) {
    if (n < FDS_THREADS || weir_dev_table_shared()) return;
    uint64_t want = 64;
    while (want < (uint64_t)n * FDS_PER_THREAD && want < FDS_MOST) want *= 2;
    if (want <= fds_reserved) return;
    struct rlimit rl;
    if (getrlimit(RLIMIT_NOFILE, &rl) != 0) return;
    if (rl.rlim_cur < want) want = rl.rlim_cur;
    if (want <= fds_reserved) return;
    int src = eventfd(0, EFD_CLOEXEC);
    if (src < 0) return;
    int high = fcntl(src, F_DUPFD_CLOEXEC, (int)(want - 1));
    if (high >= 0) {
        close(high);
        fds_reserved = want;
    }
    close(src);
}
#endif

// `n` blocks of `size` bytes of harness memory (plain `malloc`, uncounted, as `comm` copies are),
// for state a `par` keeps per branch. Not the stack: `n` step frames each holding a megabyte would
// overflow it (decision 555). Not counted: the frames are locals in the interpreter, so
// counting them would make allocation counts differ from its own.
static void *par_block(int64_t n, size_t size) {
    size_t bytes;
    void *p = NULL;
    if (!__builtin_mul_overflow((size_t)n, size, &bytes) && bytes <= PTRDIFF_MAX) p = malloc(bytes);
    if (!p) rt_halt("out of memory");
    return p;
}

// Starts a thread for branch `b`: 0, or the errno for which there is none to have.
static int thread_for(WeirThread **t, WeirBranch *b) {
    if (stress_threads && __atomic_add_fetch(&stress_started, 1, __ATOMIC_SEQ_CST) >= stress_threads) {
        __atomic_sub_fetch(&stress_started, 1, __ATOMIC_SEQ_CST);
        return EAGAIN;
    }
    int e = thread_start(t, branch_thread, b);
    if (stress_threads && e != 0) __atomic_sub_fetch(&stress_started, 1, __ATOMIC_SEQ_CST);
    return e;
}

// The branches from `from` on get no thread, for error `e`: the caller runs them once its own has
// ended. That is a schedule of the `par` as any is, for each begins when it does. None is asked for
// after the first refused: a limit that refused it refuses the next, at some calls of the kernel's
// each. The next `par` asks again, for as much, as the limit may be over by then.
static void par_go_without(int e, const WeirBranch *bs, int64_t from, int64_t n) {
    rt_enter();
    live_threads -= n - from;
    __atomic_add_fetch(&par_missing, n - from, __ATOMIC_SEQ_CST);
    int first = __atomic_fetch_add(&threads_refused, n - from, __ATOMIC_RELAXED) == 0;
    for (int64_t b = from; b < n; b++) {
        if (bs[b].serial) serial_unlink(bs[b].serial); // the token is the caller's, so none of theirs
    }
    // Whoever naps goes to wait where `starved_check` counts it.
    for (WeirSlotsRt *rt = dev_real ? live_tables : NULL; rt; rt = rt->live_next) next_notify(rt, NULL, NULL, CHOICE_QUIET);
    rt_leave();
    // Once: a program short of threads may answer nobody and be up, and nothing else would say why.
    if (first) weir_rt_tell_refused(e, from - 1, n - 1);
}

void weir_rt_stack_size(uint64_t bytes) { __atomic_store_n(&stack_asked, bytes, __ATOMIC_RELAXED); }

#if defined(__APPLE__)
int64_t weir_rt_cpu_quota(void) { return 0; }
#else
// What a group's `cpu.max` (`200000 100000`, of each second so many parts; or `max …`) allows, in whole
// CPUs and at least 1; 0 where it allows any.
static int64_t group_quota(const char *path) {
    char text[64];
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return 0;
    ssize_t n = read(fd, text, sizeof text - 1);
    close(fd);
    if (n <= 0) return 0;
    text[n] = '\0';
    long long quota, period;
    if (sscanf(text, "%lld %lld", &quota, &period) != 2 || quota <= 0 || period <= 0) return 0;
    return quota < period ? 1 : quota / period;
}

// The root's `Threads.cpu_quota()`: how many CPUs' time the process's control group (version 2) and
// those above it allow, 0 for any.
int64_t weir_rt_cpu_quota(void) {
    if (!dev_real) return 0;
    char line[4096], path[sizeof line + 32];
    FILE *f = fopen("/proc/self/cgroup", "re");
    if (!f) return 0;
    const char *group = NULL;
    while (!group && fgets(line, sizeof line, f)) {
        line[strcspn(line, "\n")] = '\0';
        if (strncmp(line, "0::/", 4) == 0) group = line + 3;
    }
    fclose(f);
    if (!group) return 0;
    int64_t least = 0;
    size_t len = strlen(group);
    for (;;) {
        while (len && group[len - 1] == '/') len--;
        snprintf(path, sizeof path, "/sys/fs/cgroup%.*s/cpu.max", (int)len, group);
        int64_t q = group_quota(path);
        if (q && (!least || q < least)) least = q;
        if (!len) return least;
        while (len && group[len - 1] != '/') len--;
    }
}
#endif

int64_t weir_rt_threads_refused(void) { return __atomic_load_n(&threads_refused, __ATOMIC_RELAXED); }

// Every CPU of the simulator's machine, the interpreter's `sched::CPUS`.
#define SIM_CPUS 3

// The root's `Threads.name_errno(b)`: the calling thread's name, at most 15 bytes with no NUL, as
// Linux keeps one. 0, or an errno.
static int thread_named(const uint8_t *b, uint64_t n) {
    char name[16] = {0};
    if (n >= sizeof name || (n && memchr(b, 0, (size_t)n))) return EINVAL;
    if (n) memcpy(name, b, (size_t)n);
    if (!dev_real) return 0;
    weir_dev_keep_name();
#if defined(__APPLE__)
    return pthread_setname_np(name);
#else
    return prctl(PR_SET_NAME, name, 0, 0, 0) == 0 ? 0 : errno;
#endif
}

// `Threads.pin_errno(b)`: the calling thread runs only on the CPUs of the mask `b`. 0, or an errno.
static int thread_pinned(const uint8_t *b, uint64_t n) {
    if (!dev_real) {
        uint8_t on = n ? b[0] & SIM_CPUS : 0;
        if (on) sim_kept_off = SIM_CPUS & ~on;
        return on ? 0 : EINVAL;
    }
#if defined(__APPLE__)
    return ENOTSUP; // no thread is kept on a CPU there
#else
    weir_dev_keep_cpus();
    return syscall(SYS_sched_setaffinity, 0, (size_t)n, b) == 0 ? 0 : errno;
#endif
}

// `Threads.cpus_errno(b)`: the mask of the CPUs the calling thread may run on into `b`. How many
// bytes that takes, or an errno below 0.
static int64_t thread_cpus(uint8_t *b, uint64_t n) {
    if (!dev_real) {
        if (n < 8 || n % 8) return -EINVAL;
        memset(b, 0, 8);
        b[0] = SIM_CPUS & ~sim_kept_off;
        return 8;
    }
#if defined(__APPLE__)
    int64_t cpus = sysconf(_SC_NPROCESSORS_ONLN), k = (cpus + 63) / 64 * 8;
    if (n < (uint64_t)k || n % 8) return -EINVAL;
    memset(b, 0, (size_t)k);
    for (int64_t i = 0; i < cpus; i++) b[i / 8] |= (uint8_t)(1 << i % 8);
    return k;
#else
    long k = syscall(SYS_sched_getaffinity, 0, (size_t)n, b);
    return k < 0 ? -errno : k;
#endif
}

// The root's `Threads` ops that answer an errno (core.md W-Root clause 10): `what` 0 `name_errno`, 1
// `pin_errno`, 2 `cpus_errno`.
void weir_rt_thread_op(int8_t what, uint8_t *b, int64_t n, WeirResult *out) {
    int64_t r = what == 0   ? -(int64_t)thread_named(b, (uint64_t)n)
                : what == 1 ? -(int64_t)thread_pinned(b, (uint64_t)n)
                            : thread_cpus(b, (uint64_t)n);
    *out = r < 0 ? result_err(-r) : (WeirResult){0, r};
}

// Threaded `par`: branches 1..n-1 on OS threads, branch 0 on the caller, then those the system
// refused a thread, in order (core.md R-Par clause 12), then a join; the lowest-index unwind is
// returned. Branch `b`'s frame is `stride` bytes past `b - 1`'s at
// `frames`, or none when `frames` is null. Under `--sequential-par` the threads are serialised
// (`WeirSerial`): the caller holds the run token through branch 0, the started threads take it
// in turn, and the caller's first `par` makes it the first thread in creation order.
static void *par_threaded(int64_t n, WeirBranchFn branch, void *env, unsigned char *frames,
                          int64_t stride, int asks) {
    WeirBranch *bs = (WeirBranch *)par_block(n, sizeof(WeirBranch));
    WeirThread **threads = (WeirThread **)par_block(n, sizeof(WeirThread *));
    WeirSerial *serial = par_threads ? NULL : (WeirSerial *)par_block(n, sizeof(WeirSerial));
    WeirSerial own;
    int64_t done = 0;
    int outer = par_mode;
    rt_enter();
    live_threads += outer ? n - 1 : n;
    int owns = serial && !serial_me;
    if (owns) {
        serial_link(&own);
        serial_me = &own;
        serial_token = &own;
    }
    for (int64_t b = 0; b < n; b++) {
        bs[b] = (WeirBranch){branch, env, frames ? frames + b * stride : NULL, b,
                             b > 0 ? fresh_id() : cur_thread, NULL, &done, NULL, sim_kept_off, NULL};
        if (serial && b > 0) {
            serial_link(&serial[b]);
            serial[b].asks = asks;
            bs[b].serial = &serial[b];
        }
    }
    rt_leave();
    // The descriptor table grown while no thread shares it (decision 14280): a `par` inside a branch
    // runs beside its siblings.
    if (dev_real && !outer) fds_reserve(n);
    // How many run on a thread of their own, the caller's first.
    int64_t own_threads = 1;
    int e = 0;
    while (own_threads < n && (e = thread_for(&threads[own_threads], &bs[own_threads])) == 0) own_threads++;
    if (own_threads < n) par_go_without(e, bs, own_threads, n);
    par_mode = n == 1 && outer != 1 && !serial && dev_real ? PAR_ALONE : 1;
    run_branch(&bs[0]);
    for (int64_t b = own_threads; b < n; b++) run_missing(&bs[b]);
    rt_enter();
    // As a thread of the `par` still: where none can go on, it looks at who sleeps (`sleep_next`).
    block_on(WAIT_JOIN, &done, own_threads - 1);
    par_mode = outer;
    // Each started thread left `live_threads` as it ended; the caller leaves it here.
    if (!outer) live_threads--;
    if (owns) {
        serial_unlink(&own);
        serial_me = NULL;
        serial_token = NULL;
    }
    rt_leave();
    for (int64_t b = 1; b < own_threads; b++) thread_join(threads[b]);
    void *u = NULL;
    for (int64_t b = 0; b < n && !u; b++) u = bs[b].unw;
    free(threads);
    free(bs);
    free(serial);
    return u;
}

// Branch `i` of `c`, by `id`.
static void crew_branch(WeirCrew *c, int64_t i, int64_t id) {
    c->branches[i] = (WeirBranch){c->branch, c->env, c->frames ? c->frames + i * c->stride : NULL, i, id,
                                  NULL, &c->ended, NULL, 0, c};
}

__attribute__((noinline)) static void hire_one(WeirSlotsRt *rt, int64_t n) {
    rt_enter();
    WeirCrew *c = __atomic_load_n(&rt->crew, __ATOMIC_RELAXED);
    if (!c || n <= c->coming) {
        rt_leave();
        return;
    }
    int64_t i = c->next++;
    c->coming++;
    live_threads++;
    if (c->next == c->width) __atomic_store_n(&rt->crew, NULL, __ATOMIC_SEQ_CST);
    crew_branch(c, i, fresh_id());
    rt_leave();
    if (i == 1 && !c->inner) fds_reserve(c->width);
    int e = thread_for(&c->threads[i], &c->branches[i]);
    rt_enter();
    int64_t asked = c->width - 1;
    int first = 0;
    c->ended++;
    if (e) {
        // A limit that refused it refuses the next: those there are do the work.
        __atomic_store_n(&rt->crew, NULL, __ATOMIC_SEQ_CST);
        c->threads[i] = NULL;
        c->coming--;
        c->ended++;
        live_threads--;
        first = __atomic_fetch_add(&threads_refused, 1, __ATOMIC_RELAXED) == 0;
    }
    if (c->over) rt_wake();
    rt_leave(); // the crew may be gone from here on
    if (first) weir_rt_tell_refused(e, i - 1, asked);
}

// The first branch here, and others as there is work for them (`WeirCrew`).
static void *par_crew(int64_t n, WeirBranchFn branch, void *env, unsigned char *frames, int64_t stride) {
    int outer = par_mode;
    WeirCrew *c = (WeirCrew *)par_block(1, sizeof(WeirCrew));
    *c = (WeirCrew){.next = 1, .width = n, .inner = outer != 0, .branch = branch, .env = env, .frames = frames,
                    .stride = stride};
    c->branches = (WeirBranch *)par_block(n, sizeof(WeirBranch));
    c->threads = (WeirThread **)par_block(n, sizeof(WeirThread *));
    weir_dev_look(&c->looks);
    rt_enter();
    if (!outer) live_threads++;
    rt_leave();
    crew_branch(c, 0, cur_thread);
    crew_me = c;
    par_mode = 1;
    run_branch(&c->branches[0]);
    crew_me = NULL;
    rt_enter();
    if (c->rt) __atomic_store_n(&c->rt->crew, NULL, __ATOMIC_SEQ_CST);
    c->over = 1;
    int64_t begun = c->next;
    block_on(WAIT_JOIN, &c->ended, 2 * (begun - 1));
    par_mode = outer;
    if (!outer) live_threads--;
    rt_leave();
    void *u = c->branches[0].unw;
    for (int64_t i = 1; i < begun; i++) {
        if (!c->threads[i]) continue;
        thread_join(c->threads[i]);
        if (!u) u = c->branches[i].unw;
    }
    free(c->threads);
    free(c->branches);
    free(c);
    return u;
}

// Sequential `par` (one thread): see `weir_rt_par`.
static void *par_sequential(int64_t n, WeirBranchFn branch, void *env, unsigned char *frames,
                            int64_t stride) {
    int64_t parent = cur_thread;
    void *u = NULL;
    if (!frames) {
        for (int64_t b = 0; b < n; b++) {
            if (b > 0) cur_thread = fresh_id();
            branch(env, b, NULL, 1, &u);
            cur_thread = parent;
            if (u) return u;
        }
        return NULL;
    }
    // A branch's thread id, or -1 once it has finished.
    int64_t *ids = (int64_t *)par_block(n, sizeof(int64_t));
    for (int64_t b = 0; b < n; b++) {
        ids[b] = b > 0 ? fresh_id() : parent;
        branch(env, b, frames + b * stride, 1, &u);
    }
    for (;;) {
        int64_t before = progress_total();
        uint8_t live = 0;
        for (int64_t b = 0; b < n; b++) {
            if (ids[b] < 0) continue;
            cur_thread = ids[b];
            int8_t s = branch(env, b, frames + b * stride, 0, &u);
            cur_thread = parent;
            if (s == 0) {
                ids[b] = -1;
                if (u) break;
            } else {
                live = 1;
            }
        }
        if (u || !live) break;
        if (progress_total() == before) {
            if (!dev_real) weir_rt_deadlock();
            // Real backend: no table moved, so the waits are on device completions. With keys
            // in flight anywhere, wait for one: pump this thread's worker, or sleep until another
            // thread applies a completion (which wakes it). With none in flight, deadlock.
            rt_enter();
            if (__atomic_load_n(&dev_live_total, __ATOMIC_RELAXED) == 0) {
                rt_leave();
                weir_rt_deadlock();
            }
            if (dev_w >= 0 && dev_workers[dev_w].nlive > 0) dev_pump(INT64_MAX);
            else {
                __atomic_add_fetch(&seq_waiting, 1, __ATOMIC_SEQ_CST);
                rt_wait_on(&rt_cond);
                __atomic_sub_fetch(&seq_waiting, 1, __ATOMIC_SEQ_CST);
            }
            rt_leave();
        }
    }
    free(ids);
    return u;
}

// What `weir_rt_par`'s `how` says: its branches may run on threads, and each begins at a
// `slot_next` (src/syntax/expr.rs `begins_at_next`), or is the same worker of one table (`is_worker`).
enum { PAR_THREADS = 1, PAR_ASKS = 2, PAR_WORKS = 4 };

// `par[th] i in 0..n` (core.md §1.3, R-Par clause 3): `n` is the width the program evaluated, so
// any `int64_t`. Branch 0 on the parent's thread, the others on fresh ones, in index order; a
// width below 1 runs none, and one past `WEIR_DEV_MAX_WORKERS` (the interpreter's
// `MAX_PAR_BRANCHES`) ends the run as its `Limit::Threads` does. A threadable site runs on
// threads, serialised under `--sequential-par`. Any other runs on the caller: `frame_size` 0, each
// branch one call; else each a step frame, started in order, then stepped round-robin until all
// finish, a round in which every live branch waits and no table changed a deadlock. The frames
// are `frame_align`-aligned, their layout's alignment (`frame.rs`): the stride a multiple of it,
// the block from `posix_memalign` past `MALLOC_ALIGN`. Returns the first branch unwind, else null.
static void *par_run(int64_t n, WeirBranchFn branch, void *env, int64_t frame_size,
                     int64_t frame_align, uint8_t how) {
    if (n > WEIR_DEV_MAX_WORKERS) exit_inconclusive("threads limit exhausted");
    if (n <= 0) return NULL;
    int64_t al = frame_align > 0 ? frame_align : 1;
    int64_t stride = (frame_size + al - 1) / al * al;
    unsigned char *frames = NULL;
    if (frame_size && al <= MALLOC_ALIGN) {
        frames = (unsigned char *)par_block(n, (size_t)stride);
    } else if (frame_size) {
        size_t bytes;
        if (__builtin_mul_overflow((size_t)n, (size_t)stride, &bytes) || bytes > PTRDIFF_MAX
            || !(frames = (unsigned char *)harness_alloc_aligned(bytes, (size_t)al))) {
            rt_halt("out of memory");
        }
    }
    void *u = !(how & PAR_THREADS) ? par_sequential(n, branch, env, frames, stride)
              : n > 1 && (how & PAR_WORKS) && dev_real && par_threads
                  ? par_crew(n, branch, env, frames, stride)
                  : par_threaded(n, branch, env, frames, stride, (how & PAR_ASKS) != 0);
    free(frames);
    return u;
}

typedef struct WeirPar {
    int64_t n;
    WeirBranchFn branch;
    void *env;
    int64_t frame_size, frame_align;
    uint8_t how;
    void *unw;
} WeirPar;

static void par_grown(void *with) {
    WeirPar *p = (WeirPar *)with;
    p->unw = par_run(p->n, p->branch, p->env, p->frame_size, p->frame_align, p->how);
}

// The branches the caller runs have the stack the program asked for, as those on other threads do.
void *weir_rt_par(int64_t n, WeirBranchFn branch, void *env, int64_t frame_size,
                  int64_t frame_align, uint8_t how) {
    WeirPar p = {n, branch, env, frame_size, frame_align, how, NULL};
    if (stack_grown(par_grown, &p)) return p.unw;
    return par_run(n, branch, env, frame_size, frame_align, how);
}
#endif

#if !defined(WEIR_RT_REPORT)
static int coins_space(char c) { return c == ' ' || c == '\t' || c == '\n' || c == '\r'; }

// Appends a `--coins` path (`7,13`: the increasing indices of its `true` answers, or `(none)`)
// to the answers, as `coins::CoinPath::parse` reads one; anything else exits 2, and so does a
// pause of a world's task (`p0`, systems.md §21.17) or a weak-memory choice (`w0`, core.md §4),
// which only the interpreter can make.
static void parse_coins(const char *s) {
    while (coins_space(*s)) s++;
    if (strncmp(s, "(none)", 6) == 0) {
        const char *t = s + 6;
        while (coins_space(*t)) t++;
        if (*t == '\0') return;
    }
    if (*s == '\0') return;
    for (;;) {
        while (coins_space(*s)) s++;
        const char *item = s;
        if (*s == 'p' && s[1] >= '0' && s[1] <= '9') {
            int len = (int)strcspn(item, ",");
            while (len > 0 && coins_space(item[len - 1])) len--;
            fprintf(stderr,
                    "weir: `--coins` item `%.*s` pauses a world's task after an atomic operation, "
                    "which only the interpreter replays (`weir run --coins`): natively a task runs "
                    "on between its suspensions\n",
                    len, item);
            exit(2);
        }
        if (*s == 'w' && s[1] >= '0' && s[1] <= '9') {
            int len = (int)strcspn(item, ",");
            while (len > 0 && coins_space(item[len - 1])) len--;
            fprintf(stderr,
                    "weir: `--coins` item `%.*s` is a weak-memory choice, which store an atomic "
                    "load reads or where a store goes, which only the interpreter replays (`weir "
                    "run --coins`): natively the hardware makes it\n",
                    len, item);
            exit(2);
        }
        uint64_t v = 0;
        while (*s >= '0' && *s <= '9' && v <= UINT32_MAX) v = v * 10 + (uint64_t)(*s++ - '0');
        const char *digits_end = s;
        while (coins_space(*s)) s++;
        if (digits_end == item || v > UINT32_MAX || (*s != ',' && *s != '\0') ||
            (coins_n > 0 && v <= coins_true[coins_n - 1])) {
            int len = (int)strcspn(item, ",");
            while (len > 0 && coins_space(item[len - 1])) len--;
            fprintf(stderr,
                    "weir: `--coins` takes the increasing indices of the `true` answers (`7,13`), "
                    "not `%.*s`\n",
                    len, item);
            exit(2);
        }
        if (coins_n == coins_cap) {
            coins_cap = coins_cap ? coins_cap * 2 : 16;
            coins_true = (uint32_t *)realloc(coins_true, coins_cap * sizeof *coins_true);
            if (!coins_true) abort();
        }
        coins_true[coins_n++] = (uint32_t)v;
        if (*s == '\0') return;
        s++;
    }
}

// The process's arguments and environment (decision 4135): the arguments after the program's
// name and the program's name (`argv[0]`), kept by `weir_rt_init`, and a copy of every
// `name=value` of the environment in its order, taken at the first `Env.var` or `Env.var_at`
// (`env_load`), not at start: a program that reads no variable pays for no copy. Weir sets no
// variable, so the copy equals one taken at start unless linked C changed the environment in
// between. Read by `Env.arg`, `Env.program`, `Env.var` and `Env.var_at` and written by nothing
// after. Under `WEIR_DEVICE=sim` the run is the simulated world, the interpreter's library
// default: the arguments, input the run was given (decision 5398), but no program name, no
// variables and the simulated file tree. Harness memory, so allocation counts stay the
// interpreter's.
static char **env_args = NULL;
static int64_t env_nargs = 0;
static const char *env_prog = NULL;
static char **env_vars = NULL;
static int64_t env_nvars = 0;

extern char **environ;

// Whether `environ` entry `e` is a variable: the interpreter's `std::env::vars_os` skips an entry
// with no `=` after its first byte (`NOEQ`, `=x`, the empty one), so `Env.var_at` counts the same
// entries and answers only `NAME=VALUE` strings (decision 11701).
static int env_entry_kept(const char *e) { return e[0] && strchr(e + 1, '='); }

// The variables of `environ` kept by `env_entry_kept`, copied into one block: their pointers, then
// their bytes.
static void env_snapshot(void) {
    size_t n = 0, kept = 0, bytes = 0;
    for (; environ && environ[n]; n++) {
        if (env_entry_kept(environ[n])) {
            kept++;
            bytes += strlen(environ[n]) + 1;
        }
    }
    char **vars = (char **)raw_grow(NULL, kept * sizeof(char *) + bytes + 1, 1);
    char *at = (char *)(vars + kept);
    kept = 0;
    for (size_t i = 0; i < n; i++) {
        const char *e = environ[i];
        if (!env_entry_kept(e)) continue;
        size_t k = strlen(e) + 1;
        memcpy(at, e, k);
        vars[kept++] = at;
        at += k;
    }
    env_vars = vars;
    env_nvars = (int64_t)kept;
}

// The snapshot, taken once whichever thread asks first; none under the simulator.
static void env_load(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    if (dev_real) pthread_once(&once, env_snapshot);
}

// Copies `v` (`n` bytes) into `b` as far as its `cap` bytes hold, and answers its whole length.
static void env_answer(const char *v, size_t n, uint8_t *b, uint64_t cap, WeirResult *out) {
    size_t k = n < cap ? n : (size_t)cap;
    if (k) memcpy(b, v, k);
    *out = (WeirResult){0, (int64_t)n};
}

// The root's `Env.arg(i, b)` (W-Root clause 4): the `i`th argument (0 the first after the runtime's
// flags) into `b`, its result (tag, value) in `out`; past the last `Err(ENOENT)`.
void weir_rt_env_arg(uint64_t i, uint8_t *b, uint64_t cap, WeirResult *out) {
    if (i >= (uint64_t)env_nargs) {
        *out = result_err(ENOENT);
        return;
    }
    env_answer(env_args[i], strlen(env_args[i]), b, cap, out);
}

// The root's `Env.program(b)` (systems.md §27.8): the program's name into `b`; `Err(ENOENT)` when
// the process was started with none, and on the simulator.
void weir_rt_env_program(uint8_t *b, uint64_t cap, WeirResult *out) {
    if (!env_prog) {
        *out = result_err(ENOENT);
        return;
    }
    env_answer(env_prog, strlen(env_prog), b, cap, out);
}

// The root's `Env.var(name, b)`: the first variable named `name` into `b`; `Err(ENOENT)` when
// unset, `Err(EINVAL)` for a name no variable can have (empty, or holding `=` or NUL).
void weir_rt_env_var(const uint8_t *name, uint64_t n, uint8_t *b, uint64_t cap, WeirResult *out) {
    *out = result_err(EINVAL);
    if (n == 0 || memchr(name, '=', (size_t)n) || memchr(name, 0, (size_t)n)) return;
    *out = result_err(ENOENT);
    env_load();
    for (int64_t i = 0; i < env_nvars; i++) {
        const char *e = env_vars[i];
        if (strncmp(e, (const char *)name, (size_t)n) == 0 && e[n] == '=') {
            env_answer(e + n + 1, strlen(e + n + 1), b, cap, out);
            return;
        }
    }
}

// The root's `Env.var_at(i, b)` (systems.md §27.8): the `i`th variable of the snapshot, in the
// environment's order, as `NAME=VALUE` into `b`; past the last `Err(ENOENT)`.
void weir_rt_env_var_at(uint64_t i, uint8_t *b, uint64_t cap, WeirResult *out) {
    env_load();
    if (i >= (uint64_t)env_nvars) {
        *out = result_err(ENOENT);
        return;
    }
    env_answer(env_vars[i], strlen(env_vars[i]), b, cap, out);
}

// The root's `Stdin` (decision 4502): fd 0 through a buffer of the runtime's own, so a line read
// takes one `read` per buffer, not per byte. Under `WEIR_DEVICE=sim` the input is the simulated
// world's, already at its end, as the interpreter's library default. Its own lock: a thread
// waiting for input holds no other thread up.
static pthread_mutex_t stdin_lock = PTHREAD_MUTEX_INITIALIZER;
static uint8_t stdin_buf[65536];
static size_t stdin_at = 0, stdin_end = 0;

// `Stdin.read(b)` (`line` 0): the bytes the buffer holds, else those one `read` brings, as many
// as `cap` holds; `Stdin.read_line(b)` (`line` 1): up to and including the next `\n`, reading on
// until one comes, the input ends or `cap` is reached. The count, 0 at the end of the input; an
// error after some bytes answers those bytes, before any its errno.
void weir_rt_stdin_read(uint8_t *b, uint64_t cap, int8_t line, WeirResult *out) {
    *out = (WeirResult){0, 0};
    if (!dev_real) return;
    // A prompt is seen before its answer is waited for.
    out_flush();
    pthread_mutex_lock(&stdin_lock);
    uint64_t n = 0;
    while (n < cap) {
        if (stdin_at == stdin_end) {
            ssize_t k = read(0, stdin_buf, sizeof stdin_buf);
            if (k < 0 && errno == EINTR) continue;
            if (k < 0) {
                if (n == 0) *out = result_err(errno);
                break;
            }
            if (k == 0) break;
            stdin_at = 0;
            stdin_end = (size_t)k;
        }
        size_t take = stdin_end - stdin_at;
        if (take > cap - n) take = (size_t)(cap - n);
        int done = !line;
        if (line) {
            uint8_t *nl = memchr(stdin_buf + stdin_at, '\n', take);
            if (nl) {
                take = (size_t)(nl - (stdin_buf + stdin_at)) + 1;
                done = 1;
            }
        }
        memcpy(b + n, stdin_buf + stdin_at, take);
        stdin_at += take;
        n += take;
        if (done) break;
    }
    if (out->tag == 0) out->val = (int64_t)n;
    pthread_mutex_unlock(&stdin_lock);
}

// The root's `Terminal` ops (systems.md §28.2): whether fd `fd` is a terminal. Never under
// `WEIR_DEVICE=sim` or `--report`, whose answers are the interpreter's.
uint8_t weir_rt_is_terminal(int8_t fd) {
    return dev_real && !report && isatty(fd);
}

// Its columns, or its `rows`, of the first of stdout, stderr and stdin that is one; 0 where none is.
int64_t weir_rt_terminal_size(int8_t rows) {
    static const int streams[] = {1, 2, 0};
    if (!dev_real || report) return 0;
    for (int i = 0; i < 3; i++) {
        struct winsize w = {0};
        if (ioctl(streams[i], TIOCGWINSZ, &w) == 0) return rows ? w.ws_row : w.ws_col;
    }
    return 0;
}

// The run ends `exit <code>` (W-Root clause 4): `main` returned `ExitCode { code }`, or the root's
// `Exit.exit(code)` unwound all of it. The process exits with `code`, printing nothing more
// without `--report`.
__attribute__((noreturn))
void weir_rt_exit(uint8_t code) {
    rt_exit_begin();
    if (report) {
        out_sep();
        fprintf(stdout, "outcome: exit %u\n", (unsigned)code);
        print_trace();
    }
    streams_end(code);
    exit(code);
}

// The root `Stdout.try_write(b)` (`err` 0) or `Stderr.try_write(b)` (`err` 1): `b` after what
// the root holds, all pushed to the stream, and the errno of the first write that failed since
// the last `try_write` answered, which clears it (decision 14690); `b` is not written while one
// is kept. It never ends the process. With `--report` stderr is the trace: `b` is a `stderr:`
// event unless empty, and `Ok`.
void weir_rt_stream_try(const char *b, int64_t n, int8_t err, WeirResult *out) {
    size_t len = n > 0 ? (size_t)n : 0;
    if (err && report) {
        if (len > 0) weir_rt_stderr_bytes(b, n);
        *out = (WeirResult){0, 0};
        return;
    }
    FILE *f = err ? stderr : stdout;
    int *failed = err ? &err_failed : &out_failed;
    rt_enter();
    if (err) out_flush_locked();
    if (!err && len > 0) out_last = (unsigned char)b[len - 1];
    if (!*failed && len > 0) {
        errno = 0;
        int bad = fwrite(b, 1, len, f) < len;
        stream_check(f, bad, failed, errno, 0);
    }
    if (!*failed) {
        if (!err) __atomic_store_n(&out_dirty, 0, __ATOMIC_RELAXED);
        errno = 0;
        int bad = fflush(f) != 0;
        stream_check(f, bad, failed, errno, 0);
    }
    *out = *failed ? result_err(*failed) : (WeirResult){0, 0};
    *failed = 0;
    rt_leave();
}

// Hands the program the directory a `--dir <path>[:<name>]` operand names (R-Path clause 3): the
// name after the last `:`, else the path as written. A directory that cannot be opened, or a name
// given twice, ends the process with status 2 before the program starts, as `weir run` refuses it.
static void preopen_flag(const char *spec) {
    const char *colon = strrchr(spec, ':');
    const char *name = colon ? colon + 1 : spec;
    size_t plen = colon ? (size_t)(colon - spec) : strlen(spec);
    int err = EINVAL;
    if (plen > 0 && *name) {
        char *path = (char *)malloc(plen + 1);
        if (!path) abort();
        memcpy(path, spec, plen);
        path[plen] = 0;
        err = weir_dev_preopen(name, strlen(name), path);
        free(path);
    }
    if (err) {
        fprintf(stderr, "weir: `--dir %s`: %s\n", spec, strerror(err));
        exit(2);
    }
}

// Reads one runtime flag `flag` and its operand `arg` (NULL when it has none) from `WEIR_RT`;
// what is not a flag of the runtime's ends the process with status 2 before the program starts.
static void rt_flag(const char *flag, const char *arg) {
    int takes = strcmp(flag, "--coins") == 0 || strcmp(flag, "--coins-file") == 0 ||
                strcmp(flag, "--alloc-count-file") == 0 || strcmp(flag, "--dir") == 0 ||
                strcmp(flag, "--stress-drain-us") == 0 || strcmp(flag, "--stress-threads") == 0;
    int known = takes || strcmp(flag, "--report") == 0 || strcmp(flag, "--sequential-par") == 0;
    if (!known || (takes != (arg != NULL))) {
        fprintf(stderr, "weir: WEIR_RT: `%s` %s\n", flag,
                !known ? "is not a runtime flag" : takes ? "needs an operand" : "takes no operand");
        exit(2);
    }
    if (strcmp(flag, "--report") == 0) {
        report = 1;
    } else if (strcmp(flag, "--sequential-par") == 0) {
        par_threads = 0;
    } else if (strcmp(flag, "--coins") == 0) {
        parse_coins(arg);
    } else if (strcmp(flag, "--alloc-count-file") == 0) {
        // Written at exit, so halt and unwind outcomes (which `exit`) report too.
        alloc_count_path = strdup(arg);
        if (!alloc_count_path) abort();
        atexit(write_alloc_count);
    } else if (strcmp(flag, "--dir") == 0) {
        if (dev_real) preopen_flag(arg);
    } else if (strcmp(flag, "--stress-drain-us") == 0) {
        // Decimal microseconds up to a second, so a typo cannot stall every pump (decision 11707).
        char *end;
        errno = 0;
        long us = strtol(arg, &end, 10);
        if (*arg < '0' || *arg > '9' || *end || errno || us > 1000000) {
            fprintf(stderr, "weir: WEIR_RT: `--stress-drain-us %s`: not microseconds 0..1000000\n",
                    arg);
            exit(2);
        }
        stress_drain_us = us;
    } else if (strcmp(flag, "--stress-threads") == 0) {
        char *end;
        long most = strtol(arg, &end, 10);
        if (*arg < '0' || *arg > '9' || *end || most > WEIR_DEV_MAX_WORKERS) {
            fprintf(stderr, "weir: WEIR_RT: `--stress-threads %s`: not a number of threads 0..256\n", arg);
            exit(2);
        }
        stress_threads = most + 1;
    } else {
        // `--coins-file`: a path longer than a variable may hold (the OS caps it near 128 KiB).
        FILE *f = fopen(arg, "rb");
        if (!f) abort();
        fseek(f, 0, SEEK_END);
        long n = ftell(f);
        fseek(f, 0, SEEK_SET);
        char *buf = (char *)malloc((size_t)n + 1);
        if (!buf || fread(buf, 1, (size_t)n, f) != (size_t)n) abort();
        buf[n] = '\0';
        fclose(f);
        parse_coins(buf);
        free(buf);
    }
}

#endif

// The values C has of an export's by a handle (R-ExportHandle clause 5). A handle is the number of
// a slot and the generation of its value, from 1 on, so 0 is none; a slot's state is one word, the
// same generation above how its value is held: 0 by nobody, a count of `&`s, `HANDLE_ALONE`, or
// `HANDLE_FREE` where the slot has no value. So one compare-and-swap finds the handle good and claims the
// value, and no call can end it in between. Chunks never move, so a claim takes no lock.
typedef struct WeirHandle {
    uint64_t state; // atomic
    void *block;
    uint32_t kind;
    uint32_t next; // of a slot of no value: the next such, by its number and 1
} WeirHandle;
#define HANDLE_ALONE UINT32_MAX
#define HANDLE_FREE (UINT32_MAX - 1)
#define HANDLE_CHUNK_LOG 6
#define HANDLE_CHUNKS 26
static WeirHandle *handle_chunks[HANDLE_CHUNKS]; // atomic; chunk k has 64 << k slots
static pthread_mutex_t handle_lock = PTHREAD_MUTEX_INITIALIZER;
static uint32_t handle_count = 0, handle_free = 0;

// The generation of a slot's first value. A library's is from where it was loaded, so that a handle
// of another library, or of another copy of this one, is hardly ever one of its own: C's types tell
// them apart where the host has any.
static uint64_t handle_first(void) {
#if defined(WEIR_RT_LIBRARY)
    return ((uint64_t)(uintptr_t)&handle_count * UINT64_C(0x9E3779B97F4A7C15) >> 33) + 1;
#else
    return 1;
#endif
}

// The slot of number `i`, NULL where none was made so far.
static WeirHandle *handle_at(uint32_t i) {
    uint64_t n = (uint64_t)i + (1 << HANDLE_CHUNK_LOG);
    int k = 63 - __builtin_clzll(n) - HANDLE_CHUNK_LOG;
    if (k >= HANDLE_CHUNKS) return NULL;
    WeirHandle *c = __atomic_load_n(&handle_chunks[k], __ATOMIC_ACQUIRE);
    return c ? c + (n - ((uint64_t)1 << (k + HANDLE_CHUNK_LOG))) : NULL;
}

__attribute__((noreturn, cold)) static void handle_bad(const char *who, const char *why) {
    char line[512];
    snprintf(line, sizeof line, "%s is a handle %s", who, why);
    rt_halt(line);
}

// The block of the value the handle `id` names, of the type numbered `kind`, held until
// `weir_rt_handle_release` or `weir_rt_handle_end`; `alone`: by nobody else. `who` asks, a `Str`.
void *weir_rt_handle_claim(uint64_t id, int64_t kind, uint8_t alone, const char *who) {
    uint64_t of = id >> 32 << 32;
    WeirHandle *h = of ? handle_at((uint32_t)id) : NULL;
    if (!h) handle_bad(who, "of no value");
    uint64_t was = __atomic_load_n(&h->state, __ATOMIC_RELAXED);
    for (;;) {
        if (was >> 32 != id >> 32) handle_bad(who, "of a value that is gone");
        uint32_t held = (uint32_t)was;
        if (held == HANDLE_FREE) handle_bad(who, "of no value");
        if (held >= HANDLE_FREE - 1 || (alone && held)) handle_bad(who, "in use");
        uint64_t next = alone ? of | HANDLE_ALONE : was + 1;
        if (__atomic_compare_exchange_n(&h->state, &was, next, 1, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) break;
    }
    if (h->kind != (uint32_t)kind) handle_bad(who, "of a value of another type");
    return h->block;
}

void weir_rt_handle_release(uint64_t id, uint8_t alone) {
    WeirHandle *h = handle_at((uint32_t)id);
    if (alone) {
        __atomic_store_n(&h->state, id >> 32 << 32, __ATOMIC_RELEASE);
    } else {
        __atomic_fetch_sub(&h->state, 1, __ATOMIC_RELEASE);
    }
}

// Ends the handle `id`, claimed alone: its slot is another value's, whose generation no handle of
// this one has; one whose generations are spent is nobody's.
void weir_rt_handle_end(uint64_t id) {
    WeirHandle *h = handle_at((uint32_t)id);
    uint64_t next = (id >> 32) + 1;
    pthread_mutex_lock(&handle_lock);
    __atomic_store_n(&h->state, next << 32 | HANDLE_FREE, __ATOMIC_RELEASE);
    if (next <= UINT32_MAX) {
        h->next = handle_free;
        handle_free = (uint32_t)id + 1;
    }
    pthread_mutex_unlock(&handle_lock);
}

uint64_t weir_rt_handle_new(void *block, int64_t kind) {
    pthread_mutex_lock(&handle_lock);
    uint32_t i = handle_free ? handle_free - 1 : handle_count;
    WeirHandle *h = handle_at(i);
    if (!h) {
        // The first slot of the next chunk.
        int k = 63 - __builtin_clzll((uint64_t)i + (1 << HANDLE_CHUNK_LOG)) - HANDLE_CHUNK_LOG;
        size_t n = (size_t)1 << (k + HANDLE_CHUNK_LOG);
        WeirHandle *c = k < HANDLE_CHUNKS ? (WeirHandle *)calloc(n, sizeof *c) : NULL;
        if (!c) {
            pthread_mutex_unlock(&handle_lock);
            rt_halt("out of memory");
        }
        for (size_t j = 0; j < n; j++) c[j].state = handle_first() << 32 | HANDLE_FREE;
        __atomic_store_n(&handle_chunks[k], c, __ATOMIC_RELEASE);
        h = c;
    }
    if (handle_free) {
        handle_free = h->next;
    } else {
        handle_count++;
    }
    h->block = block;
    h->kind = (uint32_t)kind;
    uint64_t of = __atomic_load_n(&h->state, __ATOMIC_RELAXED) >> 32 << 32;
    __atomic_store_n(&h->state, of, __ATOMIC_RELEASE);
    pthread_mutex_unlock(&handle_lock);
    return of | i;
}

// The CPU features the root's `Cpu` answers present (systems.md §18.4), one bit each as
// `prelude::Feature::bit` numbers them: `Sse42` 1, `Avx2` 2, `Bmi2` 4, `Avx512` 8. Filled once
// by `weir_rt_init`, before `main`'s body, and read by every `Cpu` query the build's target does
// not answer by itself (llvm.rs `Rvalue::CpuHas`).
uint64_t weir_rt_cpu = 0;

#if defined(WEIR_RT_REPORT)
// The two instructions selfhost/rt/start.weir reads the CPU by; zeros on another architecture.
void rt_cpuid(uint32_t leaf, uint32_t sub, uint32_t *to) {
#if defined(__x86_64__) || defined(__i386__)
    __cpuid_count(leaf, sub, to[0], to[1], to[2], to[3]);
#else
    (void)leaf, (void)sub;
    memset(to, 0, 4 * sizeof *to);
#endif
}
uint64_t rt_xgetbv(void) {
#if defined(__x86_64__) || defined(__i386__)
    uint32_t lo, hi;
    __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    return ((uint64_t)hi << 32) | lo;
#else
    return 0;
#endif
}
#else

// The features this CPU has and its OS saves the registers of, each its x86-64 level's whole
// set: `cpuid` leaf 1's ECX (SSE3 0, SSSE3 9, FMA 12, SSE4.1 19, SSE4.2 20, MOVBE 22, POPCNT 23,
// OSXSAVE 27, AVX 28, F16C 29), leaf 7's EBX (BMI1 3, AVX2 5, BMI2 8, AVX-512 F 16, DQ 17, CD 28,
// BW 30, VL 31), leaf 0x80000001's ECX (LZCNT 5) and `xgetbv`'s XCR0 (bits 1-2 for the YMM
// state, 5-7 too for the ZMM state). A feature includes what its effect does (`Avx2 : Sse42`,
// `Avx512 : Avx2`). None on a target without `cpuid`.
static uint64_t cpu_detect(void) {
#if defined(__x86_64__) || defined(__i386__)
    unsigned a, b, c, d;
    if (!__get_cpuid(1, &a, &b, &c, &d)) return 0;
    unsigned ecx1 = c, ebx7 = 0, ecx81 = 0;
    if (__get_cpuid_max(0, NULL) >= 7) {
        __cpuid_count(7, 0, a, b, c, d);
        ebx7 = b;
    }
    if (__get_cpuid(0x80000001, &a, &b, &c, &d)) ecx81 = c;
    uint64_t xcr0 = 0;
    if (ecx1 & (1u << 27)) {
        unsigned lo, hi;
        __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
        xcr0 = ((uint64_t)hi << 32) | lo;
    }
    uint64_t set = 0;
    unsigned v2_bits = (1u << 0) | (1u << 9) | (1u << 19) | (1u << 20) | (1u << 23);
    unsigned avx_bits = (1u << 12) | (1u << 22) | (1u << 28) | (1u << 29);
    int sse42 = (ecx1 & v2_bits) == v2_bits;
    int avx2 = sse42 && (ecx1 & avx_bits) == avx_bits && (xcr0 & 0x6) == 0x6 && (ebx7 & (1u << 5));
    unsigned bmi_bits = (1u << 3) | (1u << 8);
    unsigned v4_bits = (1u << 16) | (1u << 17) | (1u << 28) | (1u << 30) | (1u << 31);
    if (sse42) set |= 1;
    if (avx2) set |= 2;
    if ((ebx7 & bmi_bits) == bmi_bits && (ecx81 & (1u << 5))) set |= 4;
    if (avx2 && (ebx7 & v4_bits) == v4_bits) {
        int zmm = (xcr0 & 0xe0) == 0xe0;
#if defined(__APPLE__)
        // XNU enables ZMM on first use, but advertises kernel support before then.
        if (!zmm) {
            int on = 0;
            size_t len = sizeof on;
            zmm = sysctlbyname("hw.optional.avx512f", &on, &len, NULL, 0) == 0 &&
                  len == sizeof on && on;
        }
#endif
        if (zmm) set |= 8;
    }
    return set;
#else
    return 0;
#endif
}

#if defined(WEIR_RT_LIBRARY)
// A library starts nothing, and asks the CPU once it is loaded: what a host's own constructors
// call before that finds no feature. `WEIR_CPU` is not a library's to read.
// 1: before any constructor of the host's own, which start at 101.
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wprio-ctor-dtor"
__attribute__((constructor(1), used)) static void library_cpu(void) { weir_rt_cpu = cpu_detect(); }
#pragma clang diagnostic pop
#endif

// Whether the program's package says `runtime sealed`: the runtime reads no variable then.
static int env_sealed;

// The runtime's own variable `name`: unset to a sealed program, and to a process running with
// more rights than who started it, whose environment is not the program's to trust.
static const char *runtime_env(const char *name) {
    if (env_sealed) return NULL;
#if defined(__APPLE__)
    return issetugid() ? NULL : getenv(name);
#else
    return secure_getenv(name);
#endif
}

// The set `WEIR_CPU` names, as the interpreter reads it (`prelude::CpuSet::parse`): `all` (and
// unset), `none` (and empty), or features separated by commas, each bringing those it includes.
// It masks what the CPU has, never adds to it. A name that is no feature ends the process with
// the interpreter's message and status 2 before the program starts.
static uint64_t cpu_env_mask(void) {
    static const struct {
        const char *name;
        uint64_t bits;
    } names[] = {{"sse42", 1}, {"avx2", 2 | 1}, {"bmi2", 4}, {"avx512", 8 | 2 | 1}};
    const char *s = runtime_env("WEIR_CPU");
    if (!s) return ~(uint64_t)0;
#define CPU_BLANK(ch) ((ch) == ' ' || ((ch) >= '\t' && (ch) <= '\r'))
    const char *b = s, *e = s + strlen(s);
    while (b < e && CPU_BLANK(*b)) b++;
    while (e > b && CPU_BLANK(e[-1])) e--;
    if ((size_t)(e - b) == 3 && memcmp(b, "all", 3) == 0) return ~(uint64_t)0;
    if (e == b || ((size_t)(e - b) == 4 && memcmp(b, "none", 4) == 0)) return 0;
    uint64_t mask = 0;
    for (const char *p = s;;) {
        const char *end = strchr(p, ',');
        if (!end) end = p + strlen(p);
        const char *nb = p, *ne = end;
        while (nb < ne && CPU_BLANK(*nb)) nb++;
        while (ne > nb && CPU_BLANK(ne[-1])) ne--;
        size_t n = (size_t)(ne - nb), k = 0;
        while (k < sizeof names / sizeof names[0] &&
               !(strlen(names[k].name) == n && memcmp(names[k].name, nb, n) == 0))
            k++;
        if (k == sizeof names / sizeof names[0]) {
            fprintf(stderr,
                    "weir: `WEIR_CPU` names `%.*s`, which is no feature: `all`, `none`, or any of "
                    "`sse42`, `avx2`, `bmi2`, `avx512` separated by commas\n",
                    (int)n, nb);
            exit(2);
        }
        mask |= names[k].bits;
        if (!*end) break;
        p = end + 1;
    }
#undef CPU_BLANK
    return mask;
}

// The runtime's flags come from the environment variable `WEIR_RT`, never from the arguments,
// which are all the program's, a `--` among them (decision 4503): `--report`,
// `--sequential-par`, `--coins x`, `--coins-file x`, `--alloc-count-file x`, `--dir x` (each
// repeatable), written as on a command line, a flag's operand running to the next word that
// starts with `--` (so `--coins true, false` and a path holding a space read whole). Under
// `WEIR_DEVICE=sim` a `--dir` is read and set aside: the simulated world is handed no directory
// (decision 4146).
void weir_rt_init(int argc, char **argv) {
    weir_rt_cpu = cpu_detect() & cpu_env_mask();
    // A write to a socket or pipe whose reader has gone is an `Err(EPIPE)` result, as the
    // simulator gives it, never a signal ending the process with no outcome (decision 556).
    sigpipe_ignored = signal(SIGPIPE, SIG_IGN) == SIG_IGN;
    stack_guard_init();
    // `WEIR_DEVICE=sim` selects the simulator, the test oracle. Any other setting, or none, runs the
    // real backend (decision 390): on Linux io_uring, falling back to epoll, `uring` or `epoll`
    // forcing one; on Darwin kqueue, which `kqueue` names, and the others are refused.
    const char *dev = runtime_env("WEIR_DEVICE");
    if (!dev || strcmp(dev, "sim") != 0) {
        if (weir_dev_init(WEIR_DEV_MAX_WORKERS, dev) < 0) {
#if defined(__APPLE__)
            rt_halt("the device backend did not start (WEIR_DEVICE: sim or kqueue)");
#else
            rt_halt("the device backend did not start (WEIR_DEVICE: sim, uring or epoll)");
#endif
        }
        dev_real = 1;
    }
    const char *spec = runtime_env("WEIR_RT");
    if (spec) {
        // Words split at blanks; a flag's operand, its following words up to the next flag,
        // joined by single spaces.
        size_t n = strlen(spec);
        char *flag = NULL;
        char *arg = (char *)malloc(n + 1);
        if (!arg) abort();
        size_t alen = 0;
        for (const char *p = spec;;) {
            while (*p == ' ' || *p == '\t' || *p == '\n') p++;
            const char *w = p;
            while (*p && *p != ' ' && *p != '\t' && *p != '\n') p++;
            size_t wlen = (size_t)(p - w);
            if (wlen == 0 || (wlen >= 2 && w[0] == '-' && w[1] == '-')) {
                if (flag) {
                    arg[alen] = '\0';
                    rt_flag(flag, alen ? arg : NULL);
                    free(flag);
                    flag = NULL;
                }
                if (wlen == 0) break;
                flag = strndup(w, wlen);
                if (!flag) abort();
                alen = 0;
            } else if (!flag) {
                char *word = strndup(w, wlen);
                if (!word) abort();
                rt_flag(word, NULL);
            } else {
                if (alen) arg[alen++] = ' ';
                memcpy(arg + alen, w, wlen);
                alen += wlen;
            }
        }
        free(arg);
    }
    env_args = argv + 1;
    env_nargs = argc > 0 ? argc - 1 : 0;
    if (dev_real && argc > 0) {
        env_prog = argv[0];
        weir_dev_args(env_args, getenv("PATH"));
    }
}

// `weir_rt_init` of a program whose package says `runtime sealed` (docs/syntax.md "Packages").
void weir_rt_init_sealed(int argc, char **argv) {
    env_sealed = 1;
    weir_rt_init(argc, argv);
}

// Before an `op_resolve`, for the runtime in Weir, whose resolver this links; C's is `getaddrinfo`.
void weir_rt_resolves(void) {}

// `weir build --confine` (systems.md §26.4): C `main` calls it after `weir_rt_init`, before
// `main`'s body, with the root authority's bits; a kernel lacking a mechanism the program needs
// halts the binary here, naming it. The harness's `--alloc-count-file` is opened now, since the
// file it names may lie where the confined program may not open.
void weir_rt_confine(int64_t held) {
    // The main thread's guard, read now: the confined process may not open `/proc` at its fault.
#if !defined(__APPLE__)
    if (STACK_GUARD) guard_read_main();
#endif
    if (alloc_count_path) {
        alloc_count_file = fopen(alloc_count_path, "wb");
        if (!alloc_count_file) rt_halt("--confine: the --alloc-count-file did not open");
    }
    const char *why = weir_dev_confine(held);
    if (why) rt_halt(why);
}
#endif
