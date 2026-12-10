// corpus.md §5.W.25 R-array-fn-elements ❌ W-Type: a `fn` value is second-class, so no array holds one; a boxed closure (`Box[r] dyn fn…`) can be an element (decision 4350)
// The parameter's type `Array[2] fn(Int) -> Int` is ill-formed wherever it is written.
//~ ERROR W-Type @5
fn twice(x: Int) -> Int { x +% x }
fn apply(fs: Array[2] fn(Int) -> Int) -> Int { 0 }
fn main() -> Int { twice(1) }
