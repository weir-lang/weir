// Linked externs (W-Link): the interpreter runs each model, the native binary calls libc and libm.
extern "C" fn c_strlen(s: Str) -> usize with {} link "strlen" { str_len(s) }
extern "C" fn c_abs(x: i32) -> i32 with {} link "abs" { if x < 0i32 { 0i32 -% x } else { x } }
extern "C" fn c_labs(x: Int) -> Int with {} link "labs" { if x < 0 { 0 -% x } else { x } }
extern "C" fn c_toupper(c: i32) -> i32 with {} link "toupper" {
    if c >= 97i32 { if c <= 122i32 { c -% 32i32 } else { c } } else { c }
}
extern "C" fn c_fabs(x: f64) -> f64 with {} link "fabs" { if x < 0.0 { fneg(x) } else { x } }
extern "C" fn c_strncmp(a: Str, b: Str, n: usize) -> i32 with {} link "strncmp" {
    let i = 0usize;
    loop {
        if i >= n {
            break 0i32
        } else {
            let x = match byte_get(str_bytes(a), i) { Some(v) => v, None => 0u8 };
            let y = match byte_get(str_bytes(b), i) { Some(v) => v, None => 0u8 };
            let same = x == y;
            if same {
                if x == 0u8 { break 0i32 } else { i = i +% 1usize }
            } else {
                break from<u8, i32>(x) -% from<u8, i32>(y)
            }
        }
    }
}
extern "C" fn c_bcmp(a: &Array[2] i64, b: &Array[2] i64, n: usize) -> i32 with {} link "bcmp" {
    let x0 = array_get(a, 0usize);
    let y0 = array_get(b, 0usize);
    let x1 = array_get(a, 1usize);
    let y1 = array_get(b, 1usize);
    let first = x0 == y0;
    let second = x1 == y1;
    if n == 0usize { 0i32 } else if first { if n <= 8usize { 0i32 } else if second { 0i32 } else { 1i32 } } else { 1i32 }
}
extern "C" fn c_bzero(b: &mut Array[8] u8, n: usize) -> Unit with {} link "bzero" {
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
fn differs(x: i32) -> Int { if x == 0i32 { 0 } else { 1 } }
fn len(s: Str) -> Int { wrap<usize, Int>(c_strlen(s)) }
fn main() -> Int {
    event("strlen");
    let lens = len("") +% len("hello") *% 10 +% len("naïve") *% 100 +% len("tab\there") *% 1000;
    event("abs");
    let abss = from<i32, Int>(c_abs(0i32 -% 2147483647i32)) +% c_labs(0 -% 5) +% c_labs(6);
    event("toupper");
    let up = from<i32, Int>(c_toupper(97i32)) +% from<i32, Int>(c_toupper(90i32)) +% from<i32, Int>(c_toupper(48i32));
    event("fabs");
    let f = fadd(c_fabs(fneg(2.5)), c_fabs(1.25));
    let fs = if f == 3.75 { 1 } else { 0 };
    event("strncmp");
    let cmp = sign(c_strncmp("apple", "apply", 4usize)) *% 100 +% sign(c_strncmp("apple", "apply", 5usize)) *% 10 +% sign(c_strncmp("b", "a", 9usize));
    event("bcmp");
    let a: Array[2] i64 = [3i64, 4i64];
    let b: Array[2] i64 = [3i64, 5i64];
    let bc = differs(c_bcmp(&a, &b, 8usize)) *% 10 +% differs(c_bcmp(&a, &b, 16usize));
    event("bzero");
    let z: Array[8] u8 = array_repeat(0u8, 8);
    let put = byte_put(array_view_mut(&mut z), 7usize, 1u8);
    c_bzero(&mut z, 4usize);
    let kept = match byte_get(array_view(&z), 7usize) { Some(v) => from<u8, Int>(v), None => 9 };
    c_bzero(&mut z, 8usize);
    let gone = match byte_get(array_view(&z), 7usize) { Some(v) => from<u8, Int>(v), None => 9 };
    lens +% abss +% up +% fs +% cmp +% bc +% kept *% 2 +% gone
}
