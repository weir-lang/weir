// corpus.md §5.W.16 R-const-type-box ❌ W-Const

// A `Box` is not frozen: the value would hold storage in `ct`, which ends with the evaluation. Static only.
// --- shared setup ---
struct P: forget { x: Int }
// --- case ---
//~ ERROR W-Const @8
const B: Box[ct] P = new[Alloc] P { x: 1 };
fn main() -> Int { 1 }
//| const B: Box<P> = Box::new(P { x: 1 });
