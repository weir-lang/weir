// strand: a C model of the retirement loop of `reclaimer.weir` (and of the built-in budget's
// `reclaim.weir` it replaced) under two reclamation schemes, timing the retiring thread. The
// slots are rt.c's budget's (`WeirRetireNode` slots of a value's size, a pending list, glue
// through a function pointer); each value is the bench's `Node`, a key and a
// `Buf<u8>` header owning a SIZE-byte heap block, made with one `malloc` and destroyed with
// one `free`. `run.sh` checks the model against the native weir binary (same rounds, batch and
// size: the inline mode's run time and the weir program's agree within the table's spread).
//
//   inline   reclaiming on the retiring thread (decision 2021): after each batch it runs the
//            glue of every value retired so far, then reuses the slots.
//   strand   a reclaimer strand (decision 962's form): the retiring thread hands the batch's
//            list to a second thread (one atomic store) and takes the slots that thread freed
//            back with a non-blocking `try_refill` (one atomic load) over two halves of the
//            slot array; when the strand has not yet freed the half the next batch needs, the
//            retiring thread waits (counted as its stall: a real `try_refill` would yield
//            fewer slots and the batch would hit its overrun policy).
//
// Usage: strand <inline|strand> ROUNDS BATCH SIZE WORK_NS. WORK_NS of busy work between
// batches stands for the rest of a period (0: retire-only). Prints the per-batch stall of the
// retiring thread (the `reclaim` call, or the hand-off plus any wait for slots) as p50, p99 and
// max in ns, its mean per retired value, and the checksum `reclaim.weir` prints.
#define _GNU_SOURCE
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct Node {
    void (*drop_fn)(void *ptr);
    struct Node *next;
} Node;

typedef struct Value {
    int64_t key;
    uint8_t *ptr;
    int64_t len, cap;
} Value;

static void drop_value(void *p) { free(((Value *)p)->ptr); }

static uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static void busy(uint64_t ns) {
    if (!ns) return;
    uint64_t end = now_ns() + ns;
    while (now_ns() < end) {
    }
}

// rt.c's `budget_run`: each pending value's glue in retirement order.
static int64_t run_list(Node *n) {
    int64_t count = 0;
    while (n) {
        Node *next = n->next;
        n->drop_fn(n + 1);
        n = next;
        count++;
    }
    return count;
}

static _Atomic(Node *) handed;
static _Atomic int64_t freed;
static _Atomic int done;

static void *reclaimer(void *arg) {
    (void)arg;
    for (;;) {
        Node *n = atomic_exchange_explicit(&handed, NULL, memory_order_acquire);
        if (n) {
            int64_t c = run_list(n);
            atomic_fetch_add_explicit(&freed, c, memory_order_release);
        } else if (atomic_load_explicit(&done, memory_order_acquire)) {
            return NULL;
        }
    }
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "usage: strand <inline|strand> ROUNDS BATCH SIZE WORK_NS\n");
        return 2;
    }
    int strand = strcmp(argv[1], "strand") == 0;
    int64_t rounds = atoll(argv[2]), batch = atoll(argv[3]), size = atoll(argv[4]);
    uint64_t work = strtoull(argv[5], NULL, 10);
    int64_t stride = (int64_t)sizeof(Node) + (int64_t)((sizeof(Value) + 15) & ~(size_t)15);
    int64_t halves = strand ? 2 : 1;
    uint8_t *mem = malloc((size_t)(halves * batch * stride));
    uint64_t *stall = malloc((size_t)rounds * sizeof(uint64_t));
    pthread_t th;
    if (strand) pthread_create(&th, NULL, reclaimer, NULL);
    int64_t sum = 0, taken = 0;
    uint64_t t_start = now_ns();
    for (int64_t r = 0; r < rounds; r++) {
        uint8_t *next = mem + (r % halves) * batch * stride;
        Node *head = NULL, *tail = NULL;
        for (int64_t i = 0; i < batch; i++) {
            // `make(i)`: a `Buf<u8>` of capacity SIZE holding one byte.
            Value v = {i, malloc((size_t)size), 1, size};
            v.ptr[0] = 1;
            sum += v.key;
            // rt.c's `weir_rt_retire_slot`.
            Node *n = (Node *)next;
            next += stride;
            n->drop_fn = drop_value;
            n->next = NULL;
            if (tail) tail->next = n; else head = n;
            tail = n;
            memcpy(n + 1, &v, sizeof v);
        }
        uint64_t t0 = now_ns();
        if (!strand) {
            run_list(head);
        } else {
            // Hand the list over, then `try_refill` the other half: the batch before this one
            // must have been freed (`taken` counts the slots this thread has handed).
            while (atomic_load_explicit(&handed, memory_order_acquire)) {
            }
            atomic_store_explicit(&handed, head, memory_order_release);
            taken += batch;
            while (atomic_load_explicit(&freed, memory_order_acquire) < taken - batch) {
            }
        }
        stall[r] = now_ns() - t0;
        busy(work);
    }
    uint64_t t_end = now_ns();
    if (strand) {
        while (atomic_load_explicit(&freed, memory_order_acquire) < taken) {
        }
        atomic_store(&done, 1);
        pthread_join(th, NULL);
    }
    uint64_t total = 0;
    for (int64_t r = 0; r < rounds; r++) total += stall[r];
    qsort(stall, (size_t)rounds, sizeof(uint64_t), cmp_u64);
    printf("%s rounds=%lld batch=%lld size=%lld work=%llu: run %.1f ms, stall p50 %llu ns, p99 %llu "
           "ns, max %llu ns, %.1f ns per value; sum %lld\n",
           argv[1], (long long)rounds, (long long)batch, (long long)size, (unsigned long long)work,
           (double)(t_end - t_start) / 1e6, (unsigned long long)stall[rounds / 2],
           (unsigned long long)stall[rounds * 99 / 100], (unsigned long long)stall[rounds - 1],
           (double)total / (double)(rounds * batch), (long long)sum);
    free(stall);
    free(mem);
    return 0;
}
