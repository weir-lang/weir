// corpus.md §5.W.9 R-slice-len-write ❌ W-Type: assigning a slice's length
// The length is part of the view, fixed where it is made.
//~ ERROR W-Type @4
fn shrink(s: &mut Slice[_] Int) -> Unit { s.len = 0usize; }
fn main() -> Int { 0 }
