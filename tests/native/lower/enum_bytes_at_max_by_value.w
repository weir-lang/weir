// An enum whose payload is a 1 MiB byte array is built and matched by value.
// Replaces tests/native.rs `enum_bytes_at_max_by_value_differential`.
enum Msg: forget { Big(Array[1048576] u8), Small(Int) }
fn main() -> Int {
    let m = Big(array_repeat(0u8, 1048576));
    match m { Big(b) => { let n = bytes_len(array_view(&b)); if n == 1048576usize { 1 } else { 0 } }, Small(x) => x }
}

//> outcome: value 1
//> trace:
