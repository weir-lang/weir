// A view crosses to C as two arguments, its address and length; an `Option` of a pointer as the
// pointer or null, selected on its tag; a nullable result back into `Option` by a test for null
// (W-Link clauses 4–5, `A-link-views`).
// Replaces tests/native/link.rs `views_and_nullable_pointers_cross_as_c_passes_them`.
// corpus.md §5.W.27 A-link-views ✅ W-Link: a view crosses to C as its address and length (`strnlen`, `wcsnlen`), an `Option` of a pointer as the pointer or null (`strtol`'s `endptr`), and a `Ptr[foreign]` result C may return null as `Option`'s `None` (`memchr`): `weir run` runs each model, a native build calls libc, and the two agree

// `strnlen(s, maxlen)` is a `&Slice u8` view, so C reads at most its length; `wcsnlen` a `&Slice i32` (glibc's 4-byte `wchar_t`) made from an inline array. `memchr` finds a byte in the first `n`, returning a pointer into its argument: C owns no such memory, but Weir types the result `Ptr[foreign] u8` so nothing outside `unsafe` reaches through it, and the model hands out an opaque nonzero handle (`ptr_from_addr`, R-Provenance clause 4), so the program reads only whether there is one. `strtol`'s `char **endptr` is an `Option<&mut Ptr[foreign] u8>`, `None` passing C's null.

//~ OUTCOME value 1012534
extern "C" fn c_strnlen(s: &Slice u8) -> usize with {} link "strnlen" {
    let n = bytes_len(s);
    let i = 0usize;
    loop {
        if i >= n {
            break n
        } else {
            let b = match byte_get(s, i) { Some(v) => v, None => 0u8 };
            if b == 0u8 { break i } else { i = i +% 1usize }
        }
    }
}
extern "C" fn c_wcsnlen(s: &Slice i32) -> usize with {} link "wcsnlen" {
    let n = s.len;
    let i = 0usize;
    loop {
        if i >= n {
            break n
        } else {
            let c = unsafe { ptr_read(ptr_offset(slice_ptr(s), i)) };
            if c == 0i32 { break i } else { i = i +% 1usize }
        }
    }
}
extern "C" fn c_memchr(s: &Array[8] u8, c: i32, n: usize) -> Option<Ptr[foreign] u8> with {} link "memchr" {
    let i = 0usize;
    loop {
        if i >= n {
            break None<Ptr[foreign] u8>
        } else {
            let b = match byte_get(array_view(s), i) { Some(v) => v, None => 0u8 };
            if from<u8, i32>(b) == c {
                break Some<Ptr[foreign] u8>(ptr_from_addr<u8>(i +% 1usize))
            } else {
                i = i +% 1usize
            }
        }
    }
}
extern "C" fn c_strtol(s: Str, end: Option<&mut Ptr[foreign] u8>, base: i32) -> Int with {} link "strtol" {
    let b = str_bytes(s);
    let n = bytes_len(b);
    let neg = match byte_get(b, 0usize) { Some(c) => c == 45u8, None => false };
    let i = if neg { 1usize } else { 0usize };
    let v = 0;
    loop {
        let c = match byte_get(b, i) { Some(c) => c, None => 0u8 };
        if i >= n {
            break
        } else if c < 48u8 {
            break
        } else if c > 57u8 {
            break
        } else {
            v = v *% from<i32, Int>(base) +% from<u8, Int>(c -% 48u8);
            i = i +% 1usize
        }
    };
    if neg { 0 -% v } else { v }
}
fn found(o: Option<Ptr[foreign] u8>) -> Int {
    match o { Some(p) => if ptr_is_null(p) { 9 } else { 1 }, None => 2 }
}
fn main() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let p1 = byte_put(array_view_mut(&mut b), 0usize, 104u8);
    let p2 = byte_put(array_view_mut(&mut b), 1usize, 105u8);
    let len = wrap<usize, Int>(c_strnlen(array_view(&b))) +% wrap<usize, Int>(c_strnlen(str_bytes("tab\there")));
    let hit = found(c_memchr(&b, 105i32, 8usize)) *% 10 +% found(c_memchr(&b, 105i32, 1usize));
    let w: Array[4] i32 = [65i32, 66i32, 0i32, 67i32];
    let wide = wrap<usize, Int>(c_wcsnlen(array_view(&w)));
    let num = c_strtol("-334", None<&mut Ptr[foreign] u8>, 10i32);
    len *% 100000 +% hit *% 1000 +% wide *% 100 -% num
}

//> outcome: value 1012534
//> trace:
