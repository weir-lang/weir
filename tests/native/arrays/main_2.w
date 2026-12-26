// Replaces tests/native/arrays.rs `main`.
fn main() -> Array[2] Array[3] u8 { [[1u8, 2u8, 255u8], array_repeat(7u8, 3usize)] }

//> outcome: value [[1, 2, 255], [7, 7, 7]]
//> trace:
