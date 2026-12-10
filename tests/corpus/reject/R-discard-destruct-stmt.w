// corpus.md §5.M.2 R-discard-destruct-stmt ❌ W-ExplicitDrop

// A destruct value is discarded by an expression statement: its destructor never runs (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
struct G: destruct {} drop { event("drop:g") }
fn main() -> Unit { G {}; () }
