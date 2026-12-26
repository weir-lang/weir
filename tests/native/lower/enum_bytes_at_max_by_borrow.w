// A by-borrow `match` on an enum that holds a 1 MiB byte array binds a `&Slice u8` into the
// scrutinee.
// Replaces tests/native.rs `enum_bytes_at_max_by_borrow_differential`.
enum Msg: forget { Big(Array[1048576] u8), Small(Int) }
fn main() -> Int {
    let a = Big(array_repeat(0u8, 1048576));
    let s = match &a { Big(b) => bytes_len(array_view(b)), Small(_) => 0usize };
    if s == 1048576usize { 1 } else { 0 }
}

//> outcome: value 1
//> trace:
