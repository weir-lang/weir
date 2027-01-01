// corpus.md §5.L.4 A-store-keep-generic-owned ✅ R-store-keep-generic-mutex-grow's `tie` with `T: owned`, the `keep` clause storing the element's value, not a borrow of it, into the other's `Mutex[Int]`: nothing behind `&T` can be handed a borrow, so `tie` leaves none in `*xs`
// Without `owned`, `tie` cannot tell that `T`'s `Mutex` holds no borrow, and the diagnostic asks for the bound (R-Store clauses 5, 14; decision 13030). Value 4.
//~ OUTCOME value 4
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Int] }
fn link_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Int| -> Unit { *p = a.i }) }
effect Link<T> { tail op link(a: keep &T, b: keep &T) -> Unit; }
handler LinkW[lk: Lock] for Link<W> shared { tail link(a: &W, b: &W) { link_w[lk](a, b) } }
fn tie<T: owned>[l: Link<T> shared, pa: Panic](xs: &Buf<T>[_]) -> Unit { l.link(buf_at<T>[pa](xs, 0usize), buf_at<T>[pa](xs, 1usize)); }
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    let xs: Buf<W>[_] = buf_new<W>[al]();
    buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Int>(0) });
    buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Int>(0) });
    with h = LinkW[lk] { tie<W>[h, pa](&xs) };
    let k = 0;
    loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Int>(0) }); k = add[pa](k, 1); } else { break } };
    let b = buf_at<W>[pa](&xs, 1usize);
    let v = lk.with_lock(&(*b).m, |p: &mut Int| -> Int { *p });
    destroy xs;
    v
}
