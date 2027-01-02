/* The library `@name@`, written in Weir. `weir build --lib` made this file: change the library.
 *
 * What the library does by itself:
 * - It needs no call to start, and any thread may call it, several at once. A constructor of yours
 *   may call it; what runs before every constructor, a `.preinit_array` or an IFUNC's resolver, may
 *   not.
 * - It sets no signal handler and reads no environment variable, and a thread it starts has ended
 *   when the call returns.
 * - It keeps nothing it was lent once the call returns. A `const char *` it answers ends in a NUL,
 *   is not yours to free, and stays.
 * - What it prints goes to `stdout` and `stderr`. Text that cannot be written is lost, and it does not
 *   say so.
 *
 * A pointer and the `size_t` after it, called as the pointer and `_len`, are a view: that many
 * elements in a row. An empty view may be a null pointer and 0.
 *
 * What you promise, which nothing checks:
 * - Any other pointer is not null and points at what its type says, for a view as many of them as
 *   the length after it, all initialised, until the call returns.
 * - What the library passes to a function of yours, you use only until that function returns.
 * - Nobody writes meanwhile what a pointer to `const` points at. Nobody else reads or writes what
 *   any other pointer points at, and no other pointer of the call reaches it.
 * - No `longjmp`, C++ exception or cancelled thread leaves a function that the library called.
 * - No call comes from a signal handler, nor from a child of `fork` that has not called `exec`.
 *
 * A struct whose one member is `handle` names a value that the library keeps for you; 0 is none.
 * - Hand each to the function that says it ends it. Until then the library keeps the value.
 * - A call panics that is given a handle which has ended, or one that is in use, by another call or
 *   as another argument of the same one, where one of the two changes or ends the value. Two may read
 *   one value at once.
 * - A handle is this library's, and this loaded copy's. Its type keeps you from giving it to another.
 *
 * A struct that is declared here and has no members is the library's to look into: what you have is
 * an address it passed to a function of yours, to hand back before that function returns.
 *
 * A panic of the library calls `@name@_panic`, if you define it, on the thread that panicked. The
 * message ends in a NUL past its `len` bytes. It may report and end the process its own way, and may
 * not `longjmp` out; if it returns, the library calls `abort`. Two threads may be in it at once.
 * Where there is none, the message goes to standard error before `abort`.
 *
 * The library finds the function where the linker shows it: in an object file of the program that is
 * linked with the library. One in a static archive counts only if something else of its object is
 * used. A program that loads the library by `dlopen` shows it by linking with `-rdynamic`.
 */
#ifndef WEIR_@NAME@_H
#define WEIR_@NAME@_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

__attribute__((visibility("default"))) void @name@_panic(const uint8_t *msg, size_t len);

/* A compiler that lays a struct out otherwise, as `-fpack-struct` has it do, stops here. */
#if !defined(__cplusplus)
#define WEIR_@NAME@_LAID(same) \
    __extension__ _Static_assert(same, "a struct of @name@ is laid out otherwise in the library")
#elif __cplusplus >= 201103L
#define WEIR_@NAME@_LAID(same) \
    static_assert(same, "a struct of @name@ is laid out otherwise in the library")
#else
#define WEIR_@NAME@_LAID(same) typedef char @name@_laid[(same) ? 1 : -1]
#endif
@body@
#undef WEIR_@NAME@_LAID

#ifdef __cplusplus
}
#endif

#endif
