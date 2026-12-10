// corpus.md §5.K.2 R-drop-linear-field-unconsumed ❌ R-Linear

// --- shared setup ---
struct Tx: linear {}
// --- case ---
// A `destruct` parent may own a linear field only if its destructor consumes it (linear monitor). A `destruct` parent may own a linear field only if its destructor consumes it; this one does not.
//~ ERROR R-Linear @9
//~ UNCHECKED violation linear
struct H: destruct { t: Tx } drop { () }
fn main() -> Unit { let h = H { t: Tx {} }; destroy h }
//| struct H: destruct { t: Tx } drop { () }
