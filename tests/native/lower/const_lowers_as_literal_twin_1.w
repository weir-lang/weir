// C1 (systems.md §12.8): a `const` lowers as its literal twin.
// Replaces tests/native.rs `const_lowers_as_literal_twin_differential`.
struct P: forget { a: u8, b: u8 }
const Q: P = P { a: 3u8, b: 4u8 };
const O: Option<u8> = Some<u8>(9u8);
fn main() -> u8 { let p = Q; match O { Some(x) => p.a +% p.b +% x, None => 0u8 } }

//> outcome: value 16
//> trace:
