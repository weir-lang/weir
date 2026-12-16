// corpus.md §5.W.9 R-slice-unsized ❌ W-Type: a `Slice` parameter by value
// A view is unsized: only `&Slice T` and `&mut Slice T` are values.
//~ ERROR W-Type @4
fn f(s: Slice Int) -> Unit { () }
fn main() -> Int { 0 }
