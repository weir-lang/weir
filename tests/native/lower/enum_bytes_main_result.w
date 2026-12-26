// A `main` whose result is an enum holding a 1 MiB byte array is written through the C wrapper's
// out-pointer and printed from there: both opt levels print what the interpreter does.
// Replaces tests/native.rs `enum_bytes_main_result_differential`.
enum Msg: forget { Big(Array[1048576] u8), Small(Int) }
fn main() -> Msg {
    Big(array_repeat(0u8, 1048576))
}

//> outcome: value Big(..)
//> trace:
