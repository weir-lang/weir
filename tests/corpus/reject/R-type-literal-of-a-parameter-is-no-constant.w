// corpus.md §5.K.208 R-type-literal-of-a-parameter-is-no-constant ❌ W-Type: `&[1, n]` borrows an array literal that holds a parameter, which is no constant's storage
// Found by breaking the self-hosted check: without what `all_constant` (place.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR W-Type @5
//~ UNCHECKED ill-formed
fn pick(n: Int) -> &Array[2] Int { &[1, n] }
fn main() -> Int { let p = pick(3); 0 }
