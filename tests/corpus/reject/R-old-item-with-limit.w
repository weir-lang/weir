// corpus.md §5.M.4 R-old-item-with-limit ❌ PARSE (grammar) A function's limit is written `within B` after its result type: the old form `with B` is refused, with the machine-applicable fix that writes `within`

// The fix parenthesises a result type ending in a `fn` type, whose own limit slot would take the `within` otherwise.
//~ PARSE @6
limit nodiv = ground { halt };
fn g() -> Int with nodiv { 1 }
fn main() -> Int { g() }
