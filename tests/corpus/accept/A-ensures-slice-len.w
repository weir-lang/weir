// corpus.md §5.W.3 A-ensures-slice-len ✅ R-EnsureFact: `read_at` declares `result <= buf.len` over a slice parameter; the call writes through `&mut` but a slice's length lives in the borrow, so after it `n - 1` indexes the view under `0 < n`
// The atom is over the length the callee received, fixed in a ghost term at the call; the caller's `s.len` is that value still, as no code writes a view's length.
//~ OUTCOME value 1
use std::slice::{get as slice_get};
fn read_at(buf: &mut Slice[_] u8, at: usize) -> usize ensures result <= buf.len {
    if at < buf.len { at } else { buf.len }
}
fn main() -> u8 {
    let a = array_repeat(1u8, 8usize);
    let s = array_view_mut(&mut a);
    let n = read_at(s, 3usize);
    if 0usize < n { slice_get<u8>(&*s, sub_proved(n, 1usize)) } else { 0u8 }
}
