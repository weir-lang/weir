// A 1 MiB byte array inside a struct is built, passed by value and returned by value: both opt
// levels compile it, match the interpreter and allocate the same.
// Replaces tests/native.rs `bytes_at_max_by_value_differential`.
struct Holder: forget { tag: Int, buf: Array[1048576] u8 }
fn make(t: Int) -> Holder { Holder { tag: t, buf: array_repeat(0u8, 1048576) } }
fn take(h: Holder) -> Int { h.tag }
fn main() -> Int {
    let h = make(7);
    let n = bytes_len(array_view(&h.buf));
    let t = take(h);
    if n == 1048576usize { t +% 1 } else { t }
}

//> outcome: value 8
//> trace:
