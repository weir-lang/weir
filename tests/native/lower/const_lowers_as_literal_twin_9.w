// C1 (systems.md §12.8): a `const` lowers as its literal twin.
// Replaces tests/native.rs `const_lowers_as_literal_twin_differential`.
const O: Option<u8> = None<u8>;
fn main() -> Option<u8> { O }

//> outcome: value None
//> trace:
