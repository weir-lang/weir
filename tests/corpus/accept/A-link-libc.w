// corpus.md §5.W.27 A-link-libc ✅ W-Link: externs linked to libc's `strlen`, `abs`, `memcmp` and `bzero`: `weir run` runs each model body, a native build calls libc, and the two agree

// The body of a linked extern is its model, checked as any extern's body; only native lowering reads the symbol, so the verdict is the body's alone (design Principle 5). `memcmp`'s magnitude is libc's own, so the program reads its sign. `bzero` returns `void`, which native code reads as `()`. A `&Array[4] u8` or `&mut Array[4] u8` is a pointer to the 4 bytes, and a `Str` a pointer to its NUL-terminated bytes.

//~ OUTCOME value 1271
extern "C" fn c_strlen(s: Str) -> usize with {} link "strlen" { str_len(s) }
extern "C" fn c_abs(x: i32) -> i32 with {} link "abs" { if x < 0i32 { 0i32 -% x } else { x } }
extern "C" fn c_memcmp(a: &Array[4] u8, b: &Array[4] u8, n: usize) -> i32 with {} link "memcmp" {
    let i = 0usize;
    loop {
        if i >= n {
            break 0i32
        } else {
            let x = match byte_get(array_view(a), i) { Some(v) => v, None => 0u8 };
            let y = match byte_get(array_view(b), i) { Some(v) => v, None => 0u8 };
            let same = x == y;
            if same {
                i = i +% 1usize
            } else {
                break from<u8, i32>(x) -% from<u8, i32>(y)
            }
        }
    }
}
extern "C" fn c_bzero(b: &mut Array[4] u8, n: usize) -> Unit with {} link "bzero" {
    let i = 0usize;
    loop {
        if i >= n {
            break
        } else {
            let put = byte_put(array_view_mut(b), i, 0u8);
            i = i +% 1usize
        }
    }
}
fn sign(x: i32) -> Int { if x < 0i32 { 0 -% 1 } else if x > 0i32 { 1 } else { 0 } }
fn main() -> Int {
    let a: Array[4] u8 = array_repeat(0u8, 4);
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let put = byte_put(array_view_mut(&mut a), 2usize, 9u8);
    let before = sign(c_memcmp(&a, &b, 4usize));
    c_bzero(&mut a, 4usize);
    let after = sign(c_memcmp(&a, &b, 4usize));
    let n = wrap<usize, Int>(c_strlen("hello, world"));
    let m = from<i32, Int>(c_abs(0i32 -% 7i32));
    n *% 100 +% m *% 10 +% before *% 2 +% after -% 1
}
