// C1 (systems.md §12.8): a `const` lowers as its literal twin.
// Replaces tests/native.rs `const_lowers_as_literal_twin_differential`.
fn main() -> Option<u8> { None<u8> }

//> outcome: value None
//> trace:
