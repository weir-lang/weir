// corpus.md §5.L.4 A-store-handler-field-finally-value ✅ R-store-handler-field-finally-mutex's `finally` storing the element's value, not a borrow of it, into the other element's `Mutex[Int]`: what `*self` reaches at its exit holds no borrow into a shape, so the `with`'s caller may grow the buffer
// The exit check of what handler code leaves behind its fields (R-Store clause 14; decision 13031) finds nothing. Value 4.
//~ OUTCOME value 4
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Int] }
fn put_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Int| -> Unit { *p = a.i }) }
effect Nop { tail op nop() -> Unit; }
handler Fin[lk: Lock, pa: Panic](xs: &Buf<W>[_]) for Nop {
    tail nop() { () }
    finally { put_w[lk](buf_at<W>[pa](self.xs, 0usize), buf_at<W>[pa](self.xs, 1usize)); }
}
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    let xs: Buf<W>[_] = buf_new<W>[al]();
    buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Int>(0) });
    buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Int>(0) });
    with h = Fin[lk, pa](&xs) { () };
    let k = 0;
    loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Int>(0) }); k = add[pa](k, 1); } else { break } };
    let b = buf_at<W>[pa](&xs, 1usize);
    let v = lk.with_lock(&(*b).m, |p: &mut Int| -> Int { *p });
    destroy xs;
    v
}
