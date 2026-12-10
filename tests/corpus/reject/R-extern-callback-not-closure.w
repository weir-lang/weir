// corpus.md §5.M.1 R-extern-callback-not-closure ❌ W-Type

// An extern function's callback parameter needs a closure (its summary decides the ABI check).
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
extern "C" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn main() -> Int { sort_by(1, 2) }
