// corpus.md §5.S.2 A-loan-handle-view-call-after ✅ value 8: an `&mut` view of an array handed to a call after the borrow of its element was last read (hole 6581's neighbour)
// The element borrow is read before the view is made, so `go` is handed the view alone.
//~ OUTCOME value 8
use std::slice::{get_mut as slice_get_mut};
fn go(h: &mut Slice[_] Int) -> Int {
    if 0usize < h.len { let e = slice_get_mut<Int>(h, 0usize); *e = 7 } else { () };
    0
}
fn main() -> Int {
    let n = [1, 2];
    let r = array_ref(&n, 0usize);
    let x = *r;
    let h = array_view_mut(&mut n);
    let y = go(h);
    array_get(&n, 0usize) +% x +% y
}
