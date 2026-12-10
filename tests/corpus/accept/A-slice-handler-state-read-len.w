// corpus.md §5.W.9 A-slice-handler-state-read-len ✅ W-Type: reading the length of a slice held in handler state
// The neighbour of R-slice-len-write-handler-state: the length is read, never assigned. Value 1.
//~ OUTCOME value 1
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
effect E { tail op poke() -> usize; }
handler H<r: region>(s: &mut Slice[r] Int) for E { tail poke() { self.s.len } }
fn main[a: Alloc, f: Free]() -> usize {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 3);
    let out = if 1usize <= v.len {
        with h = H(buf_slice_mut<Int>(&mut v, 0usize, 1usize)) { h.poke() }
    } else { 0usize };
    destroy[f] v;
    out
}
