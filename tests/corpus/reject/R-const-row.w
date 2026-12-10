// corpus.md §5.W.16 R-const-row ❌ R-Bound

// The initialiser calls `noisy` with a `Stderr` capability, which the compile-time root does not supply (it supplies `Alloc` and `Free` over `ct`, and `Panic`). Static only.
// --- shared setup ---
fn noisy[e: Stderr]() -> Int { e.write("hi"); 1 }
// --- case ---
//~ ERROR R-Bound @8
const N: Int = noisy[Stderr]();
fn main() -> Int { N }
//| const N: Int = noisy();
