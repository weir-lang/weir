// `weir bind --sym strnlen,memchr string.h`'s raw layer, refined by ABI class (W-Link) and given
// models: `strnlen`'s pointer and length are one `&Slice u8` view, and `memchr`'s result, null when
// the byte is not in the first `n`, an `Option`. `weir bind --check` passes it against string.h.
extern "C" fn strnlen(string: &Slice u8) -> usize with {} link "strnlen" {
    let n = bytes_len(string);
    let i = 0usize;
    loop {
        if i >= n {
            break n
        } else {
            let b = match byte_get(string, i) { Some(v) => v, None => 0u8 };
            if b == 0u8 { break i } else { i = i +% 1usize }
        }
    }
}
extern "C" fn memchr(s: &Array[16] u8, c: i32, n: usize) -> Option<Ptr[foreign] u8> with {} link "memchr" {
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
// Where `c` first is in `b`: the least `n` whose prefix `memchr` finds it in, else 16.
fn index_of(b: &Array[16] u8, c: i32) -> Int {
    let n = 1usize;
    loop {
        if n > 16usize {
            break 16
        } else {
            let hit = match memchr(b, c, n) { Some(p) => if ptr_is_null(p) { false } else { true }, None => false };
            if hit { break wrap<usize, Int>(n) -% 1 } else { n = n +% 1usize }
        }
    }
}
// Copies the bytes of `s` into `b` from 0, as many as fit.
fn fill(b: &mut Slice u8, s: Str) -> Unit {
    let src = str_bytes(s);
    let i = 0usize;
    loop {
        let v = match byte_get(src, i) { Some(v) => v, None => 0u8 };
        if i >= bytes_len(src) {
            break
        } else if byte_put(b, i, v) {
            i = i +% 1usize
        } else {
            break
        }
    }
}
fn main() -> Int {
    let b: Array[16] u8 = array_repeat(0u8, 16);
    fill(array_view_mut(&mut b), "weir binds C");
    let q: Array[4] u8 = array_repeat(0u8, 4);
    fill(array_view_mut(&mut q), "weir binds C");
    event("strnlen");
    let whole = wrap<usize, Int>(strnlen(array_view(&b)));
    let short = wrap<usize, Int>(strnlen(array_view(&q)));
    event("memchr");
    let space = index_of(&b, 32i32);
    let cap = index_of(&b, 67i32);
    let none = index_of(&b, 122i32);
    whole *% 1000000 +% short *% 10000 +% space *% 1000 +% cap *% 10 +% none -% 16
}
