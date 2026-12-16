// corpus.md §5.M.5 R-stdin-const ❌ R-Bound: a `const` initialiser reading `Stdin`, which the compile-time root does not supply, as R-const-row's `Stderr` (decision 4502)
// A build's input is not the program's. Static only.
// --- shared setup ---
fn first[i: Stdin]() -> usize { let b: Array[1] u8 = array_repeat(0u8, 1); match i.read(array_view_mut(&mut b)) { Ok(n) => n, Err(e) => 0usize } }
// --- case ---
//~ ERROR R-Bound @7
const N: usize = first[Stdin]();
fn main() -> usize { N }
