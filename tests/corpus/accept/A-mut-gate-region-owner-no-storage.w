// corpus.md §5.K.196 A-mut-gate-region-owner-no-storage ✅ R-Store clause 10: an `&mut Slice` of a pool `Buf` handed beside an `&Slice` of another, then both buffers pushed in the same `with`: neither the slice, owning no region storage, nor a pool buffer, its type naming `pool`, gains the pool's owner (decision 4270; value 2)
// (kills `src/check/calls.rs:985:9: replace Checker<'p>::region_unconfined -> bool with true`, `1003:9: delete !` and `1002:71: replace == with !=`, as of b3dd1345, under which the call or the pushes made a buffer depend on the pool instance and were R-Loan)
//~ OUTCOME value 2
use std::alloc::{FixedBuffer};
use std::buf::{Buf, Buf::with_capacity as buf_new, Buf::push as buf_push, Buf::slice_checked as buf_slice, Buf::slice_mut_checked as buf_slice_mut};
fn touch<o: region, b: region>(out: &mut Slice[o] i16, bank: &Slice[b] i16) -> usize { out.len +% bank.len }
fn main[pr: Process, p: Panic]() -> Int {
    let bmem = bytes_new(256usize);
    with pool = FixedBuffer[pr](&mut bmem, 0usize) {
        let bank: Buf<i16>[pool] = buf_new<i16>[pool](4usize);
        let out: Buf<i16>[pool] = buf_new<i16>[pool](4usize);
        buf_push<i16>[pool](&mut bank, 7i16);
        buf_push<i16>[pool](&mut out, 0i16);
        let n = touch(buf_slice_mut<i16>[p](&mut out, 0usize, 1usize), buf_slice<i16>[p](&bank, 0usize, 1usize));
        buf_push<i16>[pool](&mut out, 1i16);
        buf_push<i16>[pool](&mut bank, 2i16);
        destroy bank;
        destroy out;
        wrap<usize, Int>(n)
    }
}
