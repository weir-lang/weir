// corpus.md §5.L.4 A-store-keep-drop-glue-generic-owned ✅ R-store-keep-drop-glue-generic-mutex with `D<T: owned>` and the clause storing the element's value into a `Mutex[Int]`: nothing behind `&T` can be handed a borrow, so the glue leaves none in `*self.xs` (decision 13030)
// Value 4.
//~ OUTCOME value 4
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Int] }
fn link_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Int| -> Unit { *p = a.i }) }
effect Link<T> { tail op link(a: keep &T, b: keep &T) -> Unit; }
handler LinkW[lk: Lock] for Link<W> shared { tail link(a: &W, b: &W) { link_w[lk](a, b) } }
struct D<T: owned>: destruct { xs: &Buf<T>[home] } drop[l: Link<T> shared, pa: Panic] { l.link(buf_at<T>[pa](self.xs, 0usize), buf_at<T>[pa](self.xs, 1usize)) }
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    let xs: Buf<W>[_] = buf_new<W>[al]();
    buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Int>(0) });
    buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Int>(0) });
    with h = LinkW[lk] { let d = D<W> { xs: &xs }; destroy[h, pa] d; };
    let k = 0;
    loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Int>(0) }); k = add[pa](k, 1); } else { break } };
    let b = buf_at<W>[pa](&xs, 1usize);
    let v = lk.with_lock(&(*b).m, |p: &mut Int| -> Int { *p });
    destroy xs;
    v
}
