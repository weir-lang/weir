// corpus.md §5.S.2 R-loan-handle-view-call ❌ R-Loan: an `&mut` view of an array handed to a call beside a borrow of one of its elements (hole 6581, found by its hunt)
// `h = array_view_mut(&mut n)` writes `n`'s elements: its pointee `Slice[_] Int` may point into an `Array[2] Int` (`may_same`, decision 6721), so `go` is handed a writer of `n` together with `array_ref(&n, 0usize)`, which reaches it (*Handing*, at the call's line). `h` stands on a line of its own, where `&n` ending it is reported, so the call's line pins *Handing* alone (decision 10131). Unchecked, `go` writes element 0 through the view and reads it through `w`.
//~ ERROR R-Loan @14
//~ ERROR R-Loan @15
//~ UNCHECKED violation frozen-referent
use std::slice::{get_mut as slice_get_mut};
fn go(w: &Int, h: &mut Slice[_] Int) -> Int {
    if 0usize < h.len { let e = slice_get_mut<Int>(h, 0usize); *e = 7 } else { () };
    *w
}
fn main() -> Int {
    let n = [1, 2];
    let h = array_view_mut(&mut n);
    go(array_ref(&n, 0usize),
        h)
}
