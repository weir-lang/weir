// corpus.md §5.W.3 R-ensures-result-param ❌ W-Name: a parameter named `result` would hide the result an `ensures` atom names
// R-EnsureFact clause 1: the parameter is renamed, never shadowed.
//~ ERROR W-Name @4
fn f(result: usize) -> usize ensures result <= 3 { 0usize }
fn main() -> usize { f(1usize) }
