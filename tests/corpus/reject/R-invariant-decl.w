// corpus.md §5.W.11 R-invariant-decl ❌ W-Name, W-Type: invariant terms that are not integer fields of the struct
// An invariant compares the struct's own integer fields and constants.
//~ ERROR W-Name @5
//~ ERROR W-Type @6
struct A: forget copy invariant lo <= hi, x < lo { lo: usize, hi: usize, b: Bool }
struct B: forget copy invariant b <= 3usize { b: Bool }
fn main() -> usize { 0usize }
