// C1 (systems.md §12.8): a `const` lowers as its literal twin.
// Replaces tests/native.rs `const_lowers_as_literal_twin_differential`.
fn main() -> usize { let b: Array[1024] u8 = array_repeat(0u8, 1024usize); bytes_len(array_view(&b)) }

//> outcome: value 1024
//> trace:
