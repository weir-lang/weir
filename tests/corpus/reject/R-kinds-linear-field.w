// corpus.md §5.K.2 R-kinds-linear-field ❌ R-Kinds

// --- shared setup ---
struct Tx: linear {}
// --- case ---
// Destroying `H` implicitly would destroy its linear field (linear monitor). Destroying `H` implicitly would destroy its linear field; `destr(H)` must be at least `linear` unless a destructor consumes it.
//~ ERROR R-Kinds @9
//~ UNCHECKED violation linear
struct H: destruct { t: Tx }
fn main() -> Unit { let h = H { t: Tx {} }; destroy h }
//| struct H: destruct { t: Tx }
