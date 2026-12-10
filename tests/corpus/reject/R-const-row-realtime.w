// corpus.md §5.W.16 R-const-row-realtime ❌ R-Bound, R-BoundSupply

// R-const-row with a `realtime` callee: past the R-Bound at the `const`, the initialiser is checked under the run-time root's `Stderr`, whose clause row `{io, block}` `realtime` excludes (R-BoundSupply at the call); `noisy` declaring `Stderr` is no error on its own, since `realtime`'s names are open and a capability's row is held where it is supplied. Static only.
// --- shared setup ---
fn noisy[e: Stderr]() -> Int within realtime { e.write("hi"); 1 }
// --- case ---
//~ ERROR R-BoundSupply @9
//~ ERROR R-Bound @9
const N: Int = noisy[Stderr]();
fn main() -> Int { N }
