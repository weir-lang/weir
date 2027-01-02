#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "told.h"

static uint32_t early;
__attribute__((constructor(101))) static void before(void) { early = square(3); }

void told_panic(const uint8_t *msg, size_t len) {
    printf("hook: %.*s\n", (int)len, (const char *)msg);
    exit(3);
}

int main(int argc, char **argv) {
    const char *how = argc > 1 ? argv[1] : "";
    printf("early %u\n", early);
    if (!*how) {
        setvbuf(stdout, NULL, _IONBF, 0);
        int full = open("/dev/full", O_WRONLY), old = dup(1);
        dup2(full, 1);
        say(1);
        dup2(old, 1);
        clearerr(stdout);
        say(2);
    }
    told_Kept k = kept_new(5);
    told_Kept next = {k.handle + 1};
    if (!strcmp(how, "never")) kept_n(next);
#ifdef COPY
    if (!strcmp(how, "copy")) {
        void *lib = dlopen("./copy.so", RTLD_NOW | RTLD_LOCAL);
        told_Kept (*theirs)(int32_t) = (told_Kept(*)(int32_t))dlsym(lib, "kept_new");
        kept_n(theirs(6));
    }
#endif
    printf("%d\n", kept_n(k));
    kept_end(k);
    return 0;
}
