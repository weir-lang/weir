#include <pthread.h>
#include <stdint.h>

int64_t work(int64_t n);
int64_t boot(int64_t n);

static int64_t early;
__attribute__((constructor)) static void before_main(void) { early = boot(1); }
int64_t thr_early(void) { return early; }

static void *go(void *p) {
    int64_t s = 0;
    for (int i = 0; i < 2000; i++) s += work((int64_t)p);
    return (void *)s;
}

int64_t thr_run(int64_t k) {
    int64_t s = 0;
    for (int r = 0; r < 4; r++) {
        pthread_t t[8];
        for (int64_t i = 0; i < 8; i++) pthread_create(&t[i], 0, go, (void *)(i + k));
        for (int i = 0; i < 8; i++) {
            void *v;
            pthread_join(t[i], &v);
            s += (int64_t)v;
        }
    }
    return s;
}
