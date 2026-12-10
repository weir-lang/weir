// corpus.md §5.W.3 R-ensures-names-no-result ❌ W-Type: an `ensures` atom over the parameters alone (R-EnsureFact clause 1) states nothing of the result, and belongs in `requires`
// Each atom names `result` on a side (R-EnsureFact clause 1).
//~ ERROR W-Type @4
fn f(n: usize) -> usize ensures n <= 31 { 0usize }
fn main() -> usize { f(3usize) }
