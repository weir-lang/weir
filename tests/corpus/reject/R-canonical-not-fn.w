// corpus.md §5.M.2 R-canonical-not-fn ❌ R-Canonical

// `#[on_abort = g]` names a function.
//~ ERROR R-Canonical @5
#[on_abort = nothere]
struct Tx: linear {}
fn main() -> Unit { let t = Tx {}; discard t }
