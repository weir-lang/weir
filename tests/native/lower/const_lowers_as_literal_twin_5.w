// C1 (systems.md §12.8): a `const` lowers as its literal twin.
// Replaces tests/native.rs `const_lowers_as_literal_twin_differential`.
const S: Str = "weir";
fn main() -> Str { S }

//> outcome: value "weir"
//> trace:
