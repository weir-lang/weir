// corpus.md §5.W.16 A-const-ct-ambient ✅ R-Comptime: an initialiser's `_` is `ct`

// In an initialiser the ambient region `_` is the compile-time root's `ct` (systems.md §12.2), as it is `heap` in `main`: `Box[_] P` is the type of the box `new[Alloc]` makes there, and `destroy` frees it in `ct`. Value 3.
// --- shared setup ---
struct P: forget { x: Int }
// --- case ---
//~ OUTCOME value 3
const X: Int = { let b: Box[_] P = new[Alloc] P { x: 3 }; let n = b.x; destroy b; n };
fn main() -> Int { X }
