// Calls each export of edges.weir, on this thread and on eight at once.
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "edges.h"

#ifdef HOOK
// Exits as the host pleases, or returns, which is no way on.
void edges_panic(const uint8_t *msg, size_t len) {
    printf("hook: %.*s (%zu, %zu)\n", (int)len, (const char *)msg, len, strlen((const char *)msg));
    fflush(stdout);
    if (HOOK) exit(HOOK);
}
#endif

// What C finds by the same instruction.
static int wide(void) {
#ifdef __x86_64__
    return __builtin_cpu_supports("avx2") != 0;
#else
    return 0;
#endif
}

static void *turns(void *arg) {
    int64_t sum = 0;
    for (int i = 0; i < 1000; i++) sum += edges_boxes(20);
    *(int64_t *)arg = sum;
    return NULL;
}

int main(int argc, char **argv) {
    const char *end = argc > 1 ? argv[1] : "";
    edges_Point p = {40, 0.5, {0}};
    edges_move(&p, (const int16_t[2]){2, -1}, (const uint8_t *)"abc", 3);
    printf("%d %.1f %s\n", p.x, p.y, (const char *)p.tag);
    edges_Node n = {NULL, p};
    printf("%.1f\n", edges_y(&n));
    printf("%d %d %d %d %.2f\n", edges_low(511), edges_negated(-300), edges_not(true),
           edges_not(false), edges_half(0.5f));
    const int64_t v[3] = {1, 2, 3}, many[2] = {INT64_MAX, 1};
    printf("%d %d %d\n", (int)edges_len(v, 3), (int)edges_len(NULL, 0), (int)edges_sum(v, 3));
    printf("%s %s %d %d\n", edges_name(0), edges_name(1), edges_magnitude(-7), edges_wide() == wide());
    printf("host before\n");
    edges_say(1);
    printf("host after\n");
    pthread_t threads[8];
    int64_t sums[8];
    for (int i = 0; i < 8; i++) pthread_create(&threads[i], NULL, turns, &sums[i]);
    int same = 1;
    for (int i = 0; i < 8; i++) {
        pthread_join(threads[i], NULL);
        same &= sums[i] == 190000;
    }
    printf("%d %d\n", same, (int)edges_calls());
    edges_say(2);
    if (strcmp(end, "overflow") == 0) edges_sum(many, 2);
    if (strcmp(end, "abort") == 0) edges_give_up();
    printf("done\n");
    return 0;
}
