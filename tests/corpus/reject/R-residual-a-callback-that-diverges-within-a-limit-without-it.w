// corpus.md §5.K.208 R-residual-a-callback-that-diverges-within-a-limit-without-it ❌ R-Residual: `inner` runs `f` within `inner_b`, and nothing in the type of `f` holds the closure of its caller to that
// Found by breaking the self-hosted check: with a mutant of `is_within` (limits.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Residual @9
//~ UNCHECKED outcome
effect Log { tail op log(x: Int) -> Unit; }
limit inner_b = names only {} ground {};
limit withlog = names only {Log} ground {};
fn inner(f: fn(Int) -> Int) -> Int within inner_b { f(1) }
fn outer(f: fn(Int) -> Int) -> Int within withlog { inner(f) }
fn main() -> Int { 0 }
