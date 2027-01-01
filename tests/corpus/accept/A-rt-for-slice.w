// corpus.md §5.E A-rt-for-slice ✅ a counted `for` over a slice's length indexes it with no `Panic`
// The facts place the binder in `0..out.len` (W-For clause 2), which discharges `slice_ref_mut`'s
// entry fact (R-EntryFact), and the loop performs no `diverge` (R-NoAmbient clause 1).
// --- shared setup ---
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::slice_mut_checked as buf_slice_mut_checked};
use std::slice::{index_mut as slice_ref_mut};
fn render(out: &mut Slice Int) -> Unit within realtime {
    for i in 0usize..(*out).len {
        let x = slice_ref_mut<Int>(&mut *out, i);
        *x = *x +% 1
    }
}
fn main[Alloc: Alloc, Free: Free, Panic: Panic]() -> Int {
    let b: Buf<Int>[_] = buf_with_capacity<Int>[Alloc](4usize);
    for i in 0..4 { buf_push<Int>[Alloc](&mut b, i) };
    render(buf_slice_mut_checked<Int>[Panic](&mut b, 0usize, 4usize));
    let t: Int = 0;
    for i in 0usize..b.len {
        let r = buf_ref<Int>(&b, i);
        t = t +% *r
    };
    destroy b;
    t
}
