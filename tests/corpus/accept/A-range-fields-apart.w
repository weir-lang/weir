// corpus.md §5.K.203 A-range-fields-apart ✅ R-Loan clause 14: a borrow of one field of a buffer slot and a write of the slot's other field lie in the slot's element range on paths neither covers, so the write ends no loan
// `q` borrows `.a` of slot 0 through `p`; the write of `.b` through `p` does not meet it, and `q` is written and read after it. Value 8.
//~ OUTCOME value 8
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_mut as buf_mut};
struct P: forget copy { a: Int, b: Int }
fn main[al: Alloc, f: Free]() -> Int {
    let v = buf_new<P>[al]();
    buf_push<P>[al](&mut v, P { a: 1, b: 2 });
    let n = if 0usize < v.len {
        let p = buf_mut<P>(&mut v, 0usize);
        let q = &mut (*p).a;
        (*p).b = 5;
        *q = 3;
        *q +% (*p).b
    } else { 0 };
    destroy[f] v;
    n
}
