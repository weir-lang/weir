// corpus.md §5.L.4 R-store-handler-field-finally-mutex ❌ R-ShapeStable: a handler holding `&Buf<W>` stores, in its `finally`, a borrow of one element into another element's `Mutex`; the `with`'s caller then grows the buffer and reads the stored borrow
// No `keep`, no generic code: the function form (`fn tie(xs: &Buf<W>)`) is refused at its exit, but nothing judged what handler code leaves behind its fields. A clause's or `finally`'s exit now judges what `*self` reaches for shapes where a field reaches storage it may write through, a `Mutex` behind `&` among them (R-Store clause 14, R-ShapeStable clause 6). The keep-free route of hole 12778 (spikes/r13000-keep/feature.md), decision 13031. Unchecked, `raw` fires at the read.
//~ ERROR R-ShapeStable @9
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Option<&W>] }
fn put_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Option<&W>| -> Unit { *p = Some<&W>(a) }) }
effect Nop { tail op nop() -> Unit; }
handler Fin[lk: Lock, pa: Panic](xs: &Buf<W>[_]) for Nop {
    tail nop() { () }
    finally { put_w[lk](buf_at<W>[pa](self.xs, 0usize), buf_at<W>[pa](self.xs, 1usize)); }
}
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    let xs: Buf<W>[_] = buf_new<W>[al]();
    buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Option<&W>>(None<&W>()) });
    buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Option<&W>>(None<&W>()) });
    with h = Fin[lk, pa](&xs) { () };
    let k = 0;
    loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Option<&W>>(None<&W>()) }); k = add[pa](k, 1); } else { break } };
    let b = buf_at<W>[pa](&xs, 1usize);
    let v = lk.with_lock(&(*b).m, |p: &mut Option<&W>| -> Int { match *p { Some(r) => r.i, None => 0 } });
    destroy xs;
    v
}
