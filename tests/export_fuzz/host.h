// What every host of tests/export_fuzz/ has: the model of what each handle holds, the slots a thread
// keeps its handles in, and the hook. `make.py` writes the rest: a helper for each export, which calls it
// and compares, and the script.
#include <dlfcn.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum { LISTED = 24, OWN = 3, SHARED = OWN };

// A value: its numbers, and the one it holds.
typedef struct Model {
    int type, n;
    int64_t v[LISTED];
    struct Model *kid;
} Model;

// `held`: how calls that have not returned have it: 0, a count of `&`s, or -1.
typedef struct {
    uint64_t h;
    Model *m;
    int held;
} Slot;

// A thread's. `gone`: the last handle of each type that ended.
typedef struct {
    Slot s[TYPES][OWN];
    uint64_t gone[TYPES];
} Mine;

typedef void (*Inner)(Mine *);

// What a callback is given: who calls, what it ought to see, and what it does meanwhile.
typedef struct {
    Mine *x;
    Inner inner;
    int spawn;
    int n;
    int64_t v[LISTED];
    int64_t answer;
} Call;

static Slot shared[TYPES];
static _Atomic(Slot *) mail[TYPES];
static _Atomic int64_t hits[TYPES], ended[TYPES];
// How many answers were compared, which the runner reads: a host that compares nothing finds nothing.
static _Atomic long compared;
static int wrong;
// The message the hook is to hear on this thread: `expect`, then `or_else` where either will do.
static _Thread_local const char *expect, *or_else;
static _Thread_local int starts;

static _Noreturn void fail(int line, const char *what, int64_t got, int64_t want) {
    fprintf(stderr, "FAIL %s: got %lld, want %lld (host.c:%d)\n", what, (long long)got, (long long)want, line);
    _exit(6);
}
#define SAME(what, got, want) \
    do { \
        compared++; \
        int64_t got_ = (int64_t)(got), want_ = (int64_t)(want); \
        if (got_ != want_) fail(__LINE__, what, got_, want_); \
    } while (0)

// Ends the run as it has to: 3, and 7 where the library says what it ought not.
static _Noreturn void heard(const uint8_t *msg, size_t len) {
    const char *said = (const char *)msg;
    int ok = expect && strlen(said) == len;
    if (ok) ok = starts ? !strncmp(said, expect, strlen(expect)) : !strcmp(said, expect) || (or_else && !strcmp(said, or_else));
    if (!ok) fprintf(stderr, "FAIL the hook heard `%s`, want `%s`\n", said, expect ? expect : "nothing");
    _exit(ok ? 3 : 7);
}

static _Noreturn void unheard(void) {
    fprintf(stderr, "FAIL no panic, want `%s`\n", expect);
    _exit(8);
}

// A slot a call may use: to read, or alone.
static int may(const Slot *s, int alone) { return s->h && (alone ? s->held == 0 : s->held >= 0); }

static Slot *slot(Mine *x, int type, int i) { return i == SHARED ? &shared[type] : &x->s[type][i]; }

static uint64_t sum_of(const int64_t *v, int n) {
    uint64_t s = 0;
    for (int i = 0; i < n; i++) s += (uint64_t)v[i];
    return s;
}

static void done(const Model *m) {
    for (; m; m = m->kid) ended[m->type]++;
}

// Zeros, for good. Not `malloc`: ThreadSanitizer, which is not told of what this host does, would take
// the host's own hand-overs for races.
static void *room_for(size_t n) {
    static char all[1 << 27];
    static _Atomic size_t used;
    size_t at = atomic_fetch_add(&used, (n + 15) & ~(size_t)15);
    if (at + n > sizeof all) fprintf(stderr, "FAIL the host has no room left\n"), _exit(9);
    return all + at;
}

// A number of a pair is an `i32`, then a `u8`.
static int64_t narrow(int i, int64_t x) { return i ? (int64_t)(uint8_t)x : (int64_t)(int32_t)(uint32_t)(uint64_t)x; }

enum Kind { LIST, ONE, ATOMIC, PAIR, SORTS, MOOD, HOLDER };

static Model *made(int type, int kind, const int64_t *v, int n) {
    Model *m = room_for(sizeof *m);
    m->type = type;
    m->n = kind == LIST || kind == SORTS ? n : kind == PAIR ? 2 : kind == MOOD ? n > 0 : 1;
    for (int i = 0; i < m->n && i < n; i++) m->v[i] = kind == PAIR ? narrow(i, v[i]) : v[i];
    return m;
}

static void plus(Model *m, int kind, int64_t x) {
    if (kind == LIST || kind == SORTS || (kind == MOOD && m->n == 0)) {
        m->v[m->n++] = x;
    } else {
        int64_t y = (int64_t)((uint64_t)m->v[0] + (uint64_t)x);
        m->v[0] = kind == PAIR ? narrow(0, y) : y;
    }
}

static int room(const Model *m, int kind, int more) { return !(kind == LIST || kind == SORTS) || m->n + more <= LISTED; }

static uint64_t rolled(uint64_t h, uint64_t x) { return h * 31 + x; }

static void *spawned(void *arg) {
    Call *c = arg;
    c->inner(c->x);
    return NULL;
}

// The host's function that an export calls back.
static int64_t back(uint64_t ctx, const int64_t *v, size_t n) {
    Call *c = (Call *)(uintptr_t)ctx;
    SAME("the view lent to a callback", n, c->n);
    for (size_t i = 0; i < n; i++) SAME("what a callback is lent", v[i], c->v[i]);
    if (c->inner && c->spawn) {
        pthread_t t;
        if (pthread_create(&t, NULL, spawned, c)) _exit(9);
        pthread_join(t, NULL);
    } else if (c->inner) {
        c->inner(c->x);
    }
    return c->answer;
}

static void *foreign(const char *name) {
    void *lib = dlopen("./other.so", RTLD_NOW | RTLD_LOCAL);
    void *f = lib ? dlsym(lib, name) : NULL;
    if (!f) fprintf(stderr, "FAIL %s\n", dlerror()), _exit(9);
    return f;
}

static void compared_to(const char *path) {
    FILE *f = fopen(path, "w");
    if (!f) _exit(9);
    fprintf(f, "%ld\n", compared);
    fclose(f);
}

// Gives a handle to whichever thread comes next, and takes what the last one gave.
static void give(Mine *x, int type, int i) {
    Slot *s = &x->s[type][i], *new = NULL;
    if (s->held) return;
    if (s->h) new = room_for(sizeof *new), *new = *s;
    Slot *was = atomic_exchange(&mail[type], new);
    *s = was ? *was : (Slot){0};
}
