// corpus.md §5.S.2 A-loan-delta-fb-header ✅ value 2: A-loan-delta-grow-buf with the `Buf` itself in a block of the `FixedBuffer` the clause grows it through (R-Loan clause 27)
// The state borrows `&mut *bb`, a block `fb` handed out; `fb`'s clauses write `used` and blocks after it, never a block they handed out, and its state lends the region only in its own clauses (R-Loan clause 16), as plain code calling `push[fb](&mut *bb, …)` is accepted (decision 9630). Unchecked, no `noalias` access meets the header.
//~ OUTCOME value 2
use std::alloc::{FixedBuffer};
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
effect Sink { tail op put(v: u8) -> Unit; }
handler Grow[al: Alloc](mut out: &mut Buf<u8>[_]) for Sink {
    tail put(v: u8) { buf_push<u8>[al](self.out, v) }
}
fn main[p: Process]() -> usize {
    let mem = array_repeat(0u8, 4096usize);
    with fb = FixedBuffer[p](array_view_mut(&mut mem), 0usize) {
        let bb = new[fb] (buf_new<u8>[fb]());
        with g = Grow[fb](&mut *bb) { g.put(1u8); g.put(2u8) };
        let n = (*bb).len;
        destroy bb;
        n
    }
}
