// C1 (systems.md §12.8): a `const` lowers as its literal twin.
// Replaces tests/native.rs `const_lowers_as_literal_twin_differential`.
const Z: Array[8] u8 = array_repeat(0u8, 8usize);
fn main() -> usize { let b = Z; bytes_len(array_view(&b)) }

//> outcome: value 8
//> trace:
