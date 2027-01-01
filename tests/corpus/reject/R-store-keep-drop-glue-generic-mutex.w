// corpus.md §5.L.4 R-store-keep-drop-glue-generic-mutex ❌ R-ShapeStable: R-store-keep-generic-mutex-grow's perform in the drop glue of a generic `D<T>` holding `&Buf<T>`, destroyed under the handler; the caller then grows the buffer and reads the stored borrow
// The glue's capability parameter `l: Link<T>` declares `keep`, so `T` is kept in the glue's scope as in a function's (R-Store clause 5; decision 13030, found by review), and the glue's exit finds the self-borrow behind `self.xs` (decision 13031). Unchecked, `raw` fires at the read.
//~ ERROR R-ShapeStable @10
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Option<&W>] }
fn link_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Option<&W>| -> Unit { *p = Some<&W>(a) }) }
effect Link<T> { tail op link(a: keep &T, b: keep &T) -> Unit; }
handler LinkW[lk: Lock] for Link<W> shared { tail link(a: &W, b: &W) { link_w[lk](a, b) } }
struct D<T>: destruct { xs: &Buf<T>[home] } drop[l: Link<T> shared, pa: Panic] { l.link(buf_at<T>[pa](self.xs, 0usize), buf_at<T>[pa](self.xs, 1usize)) }
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    let xs: Buf<W>[_] = buf_new<W>[al]();
    buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Option<&W>>(None<&W>()) });
    buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Option<&W>>(None<&W>()) });
    with h = LinkW[lk] { let d = D<W> { xs: &xs }; destroy[h, pa] d; };
    let k = 0;
    loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Option<&W>>(None<&W>()) }); k = add[pa](k, 1); } else { break } };
    let b = buf_at<W>[pa](&xs, 1usize);
    let v = lk.with_lock(&(*b).m, |p: &mut Option<&W>| -> Int { match *p { Some(r) => r.i, None => 0 } });
    destroy xs;
    v
}
