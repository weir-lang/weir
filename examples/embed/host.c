/* A C program over the library of `stats.weir`: what it prints is what `weir run` prints of the
 * library's own `main`. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include "stats.h"

/* What the library calls when it panics. Without it the library reports and aborts by itself. */
void stats_panic(const uint8_t *msg, size_t len) {
    fprintf(stderr, "host: the library failed: %.*s\n", (int)len, (const char *)msg);
    exit(3);
}

int main(void) {
    printf("%s\n", stats_about());
    double v[4] = {0};
    const char text[] = "3 -8 1.5\n4";
    int64_t n = stats_parse((const uint8_t *)text, sizeof text - 1, v, 4);
    printf("%" PRId64 " numbers, median %.2f\n", n, stats_median(v, 4));
    stats_normalise(v, 4);
    printf("%.2f %.2f %.2f %.2f\n", v[0], v[1], v[2], v[3]);
    const int64_t few[] = {1, 2, 3}, many[] = {INT64_MAX, 1};
    printf("%" PRId64 " %" PRId64 " %" PRId64 "\n", stats_parse((const uint8_t *)"12 x", 4, v, 4),
           stats_total(few, 3), stats_total(many, 2));
    /* A handle: the library ends the program where one is used that has ended. */
    stats_Sample s = stats_sample_new();
    stats_sample_add(s, (const double[]){5, 1}, 2);
    stats_sample_add(s, (const double[]){2}, 1);
    double middle = stats_sample_median(s);
    printf("%.2f of %" PRIu64 "\n", middle, stats_sample_end(s));
    return 0;
}
