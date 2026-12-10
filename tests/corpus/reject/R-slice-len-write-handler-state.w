// corpus.md §5.W.9 R-slice-len-write-handler-state ❌ W-Type: assigning the length of a slice held in handler state
// As R-slice-len-write, through `self`; run unchecked, the interpreter refuses the assignment (decision 460; hole, found by review).
//~ ERROR W-Type @9
//~ UNCHECKED ill-formed
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
use std::slice::{get as slice_get};
fn peek(s: &Slice[_] Int) -> Int { if 50usize < s.len { slice_get<Int>(s, 50usize) } else { 0 } }
effect E { tail op poke() -> Int; }
handler H<r: region>(mut s: &mut Slice[r] Int) for E { tail poke() { self.s.len = 100usize; peek(&*self.s) } }
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 3);
    let out = if 1usize <= v.len {
        with h = H(buf_slice_mut<Int>(&mut v, 0usize, 1usize)) { h.poke() }
    } else { 0 };
    destroy[f] v;
    out
}
