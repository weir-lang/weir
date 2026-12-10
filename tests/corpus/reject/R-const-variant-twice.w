// corpus.md §5.W.16 R-const-variant-twice ❌ W-Name
// A variant named like the prelude's `Some` is W-Name and no unit is checked, so `MAYBE`, whose initialiser builds a `Some`, is not evaluated: the run would resolve `Some` to the other declaration.
//~ ERROR W-Name @4
enum Shape: forget copy { Dot(Int), Some(Int, Int) }
const MAYBE: Option<u8> = Some<u8>(7u8);
fn main() -> Int { 0 }
