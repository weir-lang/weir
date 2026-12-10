// corpus.md §5.M.1 R-if-branch-types ❌ W-Type

// The branches of an `if` agree on a type.
//~ ERROR W-Type @5
fn main() -> Int { if coin() { 1 } else { "a" } }
