// corpus.md §5.L.4 A-store-drop-glue-field-value ✅ R-store-drop-glue-field-mutex's glue storing the element's value, not a borrow of it, into the other element's `Mutex[Int]`: what `*self` reaches at the glue's exit holds no borrow into a shape (decision 13031)
// Value 4.
//~ OUTCOME value 4
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Int] }
fn put_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Int| -> Unit { *p = a.i }) }
struct D: destruct { xs: &Buf<W>[home] } drop[lk: Lock, pa: Panic] { put_w[lk](buf_at<W>[pa](self.xs, 0usize), buf_at<W>[pa](self.xs, 1usize)) }
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    let xs: Buf<W>[_] = buf_new<W>[al]();
    buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Int>(0) });
    buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Int>(0) });
    { let d = D { xs: &xs }; destroy d; };
    let k = 0;
    loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Int>(0) }); k = add[pa](k, 1); } else { break } };
    let b = buf_at<W>[pa](&xs, 1usize);
    let v = lk.with_lock(&(*b).m, |p: &mut Int| -> Int { *p });
    destroy xs;
    v
}
