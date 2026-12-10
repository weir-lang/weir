// corpus.md §5.W.3 R-ensures-result-path ❌ W-Type: `result.lo` names a field of a result that is an integer, which has none
// R-EnsureFact clause 1: `result` alone for an integer result, a field path ending at an integer field for a struct one.
//~ ERROR W-Type @4
fn f(n: usize) -> usize ensures result.lo <= n { n }
fn main() -> usize { f(1usize) }
