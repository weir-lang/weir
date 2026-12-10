// corpus.md §5.M.5 R-stdin-const ❌ R-Bound: a `const` initialiser reading `Stdin`, which the compile-time root does not supply, as R-const-row's `Stderr` (decision 4502)
// A build's input is not the program's. Static only.
// --- shared setup ---
fn first[i: Stdin]() -> usize { let b: Bytes[1] = bytes_new(1); match i.read(&mut b) { Ok(n) => n, Err(e) => 0usize } }
// --- case ---
//~ ERROR R-Bound @7
const N: usize = first[Stdin]();
fn main() -> usize { N }
