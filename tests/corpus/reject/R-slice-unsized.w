// corpus.md §5.W.9 R-slice-unsized ❌ W-Type: a `Slice` parameter by value
// A view is unsized: only `&Slice[r] T` and `&mut Slice[r] T` are values.
//~ ERROR W-Type @4
fn f(s: Slice[_] Int) -> Unit { () }
fn main() -> Int { 0 }
