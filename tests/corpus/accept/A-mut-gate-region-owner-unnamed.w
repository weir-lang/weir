// corpus.md §5.K.196 A-mut-gate-region-owner-unnamed ✅ R-Escape clause 5: a heap `Buf<i16>` handed `&mut` beside a pool `Buf` to a region-polymorphic function gains no owner of `pool`: no part of its type can hold `pool`'s storage without naming it, so it is used past the `with` that ends `pool` (R-Store clause 10; decisions 4270, 9530; value 0)
// Was R-mut-gate-region-owner-unnamed, refused (R-Escape at the push and the destroy after the `with`) while clause 5 counted a holder owning region storage under a type not naming the region as holding it unnamed. `Buf<i16>[heap]` has no continuation and no abstract part: every storage it owns is in `heap`, which its type names.
//~ OUTCOME value 0
use std::alloc::{FixedBuffer};
use std::buf::{Buf, Buf::with_capacity as buf_new, Buf::push as buf_push};
fn both<a: region, b: region>(dst: &mut Buf<i16>[a], src: &Buf<i16>[b]) -> usize { 0usize }
fn main[al: Alloc, pr: Process]() -> Int {
    let bmem = array_repeat(0u8, 256usize);
    let h: Buf<i16> = buf_new<i16>[al](2usize);
    let n = with pool = FixedBuffer[pr](array_view_mut(&mut bmem), 0usize) {
        let bank: Buf<i16>[pool] = buf_new<i16>[pool](4usize);
        buf_push<i16>[pool](&mut bank, 7i16);
        let n = both(&mut h, &bank);
        destroy bank;
        n
    };
    buf_push<i16>[al](&mut h, 6i16);
    destroy[al] h;
    wrap<usize, Int>(n)
}
