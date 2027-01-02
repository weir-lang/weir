#include <errno.h>
#include <stdio.h>
#include "names.h"

int main(void) {
    int one = 1;
    names_Row row = {.unix_ = 1, .class_ = 2, .names_Bag_ = 3, .paid = NULL};
    names_Bag bag = bag_new();
    int sum = words(1, &one, 1, 1, bag, 1, 1, NULL, 0);
    size_t len = bag_len(bag);
    bag_end(bag);
    printf("%zu %d %d %zu %d\n", count((const uint8_t *)"ab", 2, 9, 1, 1), sum,
           row_unix(&row, (const uint8_t *)&one), len, void_new().handle == 0);
    return 0;
}
