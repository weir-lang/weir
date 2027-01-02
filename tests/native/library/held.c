// Values the library keeps for C, called on eight threads: each reads two at once, and makes, changes
// and ends its own. Then the one wrong use its argument names, which ends the program.
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "held.h"

#define TEXT(s) (const uint8_t *)(s), strlen(s)

void held_panic(const uint8_t *msg, size_t len) {
    printf("%.*s\n", (int)len, (const char *)msg);
    exit(3);
}

static held_Names all;

static void *turns(void *arg) {
    long sum = 0;
    for (int i = 0; i < 500; i++) {
        held_Names own = names_new();
        names_put(own, TEXT("a"), i);
        held_Shape s = shape_new(i % 4 - 1, 2);
        sum += names_more(all, own) + names_more(all, all) + names_get(own, TEXT("a"));
        sum += s.handle ? shape_area(s) + shape_end(s) : 1000;
        names_end(own);
    }
    *(long *)arg = sum;
    return NULL;
}

static pthread_barrier_t both;

static void *changes(void *arg) {
    (void)arg;
    pthread_barrier_wait(&both);
    for (int i = 0; i < 1000000; i++) names_put(all, TEXT("x"), i);
    return NULL;
}

int main(int argc, char **argv) {
    const char *how = argc > 1 ? argv[1] : "";
    all = names_new();
    names_put(all, TEXT("x"), 1);
    names_put(all, TEXT("y"), 2);
    pthread_t threads[8];
    long sums[8];
    for (int i = 0; i < 8; i++) pthread_create(&threads[i], NULL, turns, &sums[i]);
    int same = 1;
    for (int i = 0; i < 8; i++) {
        pthread_join(threads[i], NULL);
        same &= sums[i] == sums[0];
    }
    held_Names more = names_new();
    names_put(more, TEXT("z"), 3);
    names_join(all, more);
    printf("%d %ld %d %d %d\n", same, sums[0], (int)names_get(all, TEXT("z")),
           (int)names_get(all, TEXT("no")), shape_new(-1, 1).handle == 0);
    fflush(stdout);
    if (!strcmp(how, "ended")) names_put(more, TEXT("w"), 4);
    if (!strcmp(how, "twice")) names_join(all, all);
    if (!strcmp(how, "none")) shape_area((held_Shape){0});
    if (!strcmp(how, "forged")) shape_area((held_Shape){(uint64_t)1 << 32 | 77777});
    if (!strcmp(how, "other")) shape_area((held_Shape){all.handle});
    if (!strcmp(how, "threads")) {
        pthread_barrier_init(&both, NULL, 2);
        pthread_create(&threads[0], NULL, changes, NULL);
        changes(NULL);
    }
    names_end(all);
    return 0;
}
