// C1: a `Array[n] u8` const with contents is fresh at each use (writing one copy leaves the next
// intact), alone and as a struct field.
// Replaces tests/native.rs `const_bytes_copies_read_only_global_differential`.
struct R: forget { tag: Str, buf: Array[4] u8 }
const T: Array[4] u8 = { let b = array_repeat(0u8, 4usize); byte_put(array_view_mut(&mut b), 0usize, 7u8); b };
const RT: R = R { tag: "r", buf: T };
fn first(b: &Array[4] u8) -> u8 { match byte_get(array_view(b), 0usize) { Some(x) => x, None => 0u8 } }
fn main() -> u8 {
    let a = T;
    byte_put(array_view_mut(&mut a), 0usize, 1u8);
    let b = T;
    let r = RT;
    first(&a) +% first(&b) +% first(&r.buf)
}

//> outcome: value 15
//> trace:
