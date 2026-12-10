// corpus.md §5.M.2 R-discard-linear-stmt ❌ R-Linear

// A linear value is discarded by an expression statement: nothing consumes it (linear monitor).
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
struct Tx: linear {}
fn main() -> Unit { Tx {}; () }
