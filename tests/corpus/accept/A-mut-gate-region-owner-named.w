// corpus.md §5.K.196 A-mut-gate-region-owner-named ✅ R-Store clause 10: two pool `Buf`s handed `&mut` and `&` to a region-polymorphic function and pushed again in the same `with`: a type naming `pool` confines its storage, so neither gains the pool's owner (decision 4270; value 0)
// (kills `src/check/calls.rs:985:9: replace Checker<'p>::region_unconfined -> bool with true`, `1003:9: delete !` and `1002:71: replace == with !=`, as of b3dd1345, under which the pool buffer depended on the pool instance and the next push was R-Loan)
//~ OUTCOME value 0
use std::alloc::{FixedBuffer};
use std::buf::{Buf, Buf::with_capacity as buf_new, Buf::push as buf_push};
fn both<a: region, b: region>(dst: &mut Buf<i16>[a], src: &Buf<i16>[b]) -> usize { 0usize }
fn main[pr: Process]() -> Int {
    let bmem = array_repeat(0u8, 256usize);
    with pool = FixedBuffer[pr](array_view_mut(&mut bmem), 0usize) {
        let bank: Buf<i16>[pool] = buf_new<i16>[pool](4usize);
        let out: Buf<i16>[pool] = buf_new<i16>[pool](4usize);
        buf_push<i16>[pool](&mut bank, 7i16);
        let n = both(&mut out, &bank);
        buf_push<i16>[pool](&mut out, 1i16);
        buf_push<i16>[pool](&mut bank, 2i16);
        let m = both(&mut out, &bank);
        destroy bank;
        destroy out;
        wrap<usize, Int>(n +% m)
    }
}
