// C functions called from code that suspends, their numbers of every width, a view, and an `Option` of
// a pointer each way.
effect Y { once op y(n: Int) -> Int; }
handler H[al: Alloc](k: Int) for Y {
    once y(n: Int) cont c { let r = resume c(n *% self.k); r +% 1 }
}
extern "C" fn c_abs(x: i32) -> i32 with {} link "abs" { if x < 0i32 { 0i32 -% x } else { x } }
extern "C" fn c_strlen(s: Str) -> usize with {} link "strlen" { str_len(s) }
extern "C" fn c_htons(x: u16) -> u16 with {} link "htons" { swap_bytes(x) }
extern "C" fn c_sqrtf(x: f32) -> f32 with {} link "sqrtf" { fsqrt(x) }
extern "C" fn c_floor(x: f64) -> f64 with {} link "floor" { ffloor(x) }
extern "C" fn c_strnlen(s: &Slice u8) -> usize with {} link "strnlen" { bytes_len(s) }
extern "C" fn c_strchr(s: Str, c: i32) -> Option<Ptr[foreign] u8> with {} link "strchr" {
    let b = str_bytes(s);
    for i in 0usize..bytes_len(b) {
        if from<u8, i32>(byte_at(b, i)) == c {
            return Some<Ptr[foreign] u8>(ptr_from_addr<u8>(i +% 1usize))
        } else { () }
    };
    None<Ptr[foreign] u8>()
}
fn has(s: Str, c: i32) -> Int { match c_strchr(s, c) { Some(_) => 1, None => 0 } }
fn f[y: Y](a: Int) -> Int {
    let p = c_abs(0i32 -% 5i32);
    let q = y.y(a);
    let r = c_abs(wrap<Int, i32>(0 -% q));
    let s = y.y(from<i32, Int>(r));
    from<i32, Int>(p) *% 1000 +% s +% wrap<usize, Int>(c_strlen("four"))
}
fn main[al: Alloc]() -> Int {
    let n = with h = H[al](3) { f[h](7) +% f[h](2) };
    let wide = from<u16, Int>(c_htons(0x0102u16)) +% sat<f32, Int>(c_sqrtf(81.0f32));
    let part = sat<f64, Int>(c_floor(fneg(2.5))) +% wrap<usize, Int>(c_strnlen(str_bytes("abc")));
    n *% 1000 +% wide +% part *% 7 +% has("needle", 100i32) *% 2 +% has("needle", 122i32)
}
