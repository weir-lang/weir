// corpus.md §5.S.2 A-loan-delta-grow-buf ✅ value 2: a clause grows the `Buf` its state borrows `&mut` through its row's `Alloc` (R-Loan clause 27)
// `push` is handed `self.out`, which writes what the state borrows, beside `al`, a Δ_inst capability: storage apart from all the clause receives, since the `with` handed `&mut b` beside the `al` it supplies (decision 9630). Before, `al`'s instance stood on `*self`, so the pair met there.
//~ OUTCOME value 2
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
effect Sink { tail op put(v: u8) -> Unit; }
handler Grow[al: Alloc](mut out: &mut Buf<u8>[_]) for Sink {
    tail put(v: u8) { buf_push<u8>[al](self.out, v) }
}
fn main[al: Alloc]() -> usize {
    let b = buf_new<u8>[al]();
    with g = Grow[al](&mut b) { g.put(1u8); g.put(2u8) };
    let n = b.len;
    destroy b;
    n
}
//| handler Grow(out: &mut Buf<u8>) for Sink with Alloc { tail fn put(v) { self.out.push(v) } }
