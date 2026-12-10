// corpus.md §5.L.12 R-struct-infinite-option ❌ W-Type
//~ ERROR W-Type @4
// `Option<S>` stores its payload inline, so `S` holds itself by value (W-Type clause 5).
struct S: forget { x: Int, next: Option<S> }
fn main() -> Int { let s = S { x: 1, next: None<S>() }; s.x }
