// corpus.md §5.L.4 R-store-drop-glue-field-mutex ❌ R-ShapeStable: R-store-handler-field-finally-mutex's store in a struct's drop glue: `D` holds `&Buf<W>`, its glue stores a borrow of one element into another element's `Mutex`; the caller then grows the buffer and reads the stored borrow
// Drop glue's `self` is handler storage too (R-Store clause 6): its exit judges what `*self` reaches for shapes where a field reaches a `Mutex` behind `&` (decision 13031, found by review). Unchecked, `raw` fires at the read.
//~ ERROR R-ShapeStable @8
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Option<&W>] }
fn put_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Option<&W>| -> Unit { *p = Some<&W>(a) }) }
struct D: destruct { xs: &Buf<W>[home] } drop[lk: Lock, pa: Panic] { put_w[lk](buf_at<W>[pa](self.xs, 0usize), buf_at<W>[pa](self.xs, 1usize)) }
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    let xs: Buf<W>[_] = buf_new<W>[al]();
    buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Option<&W>>(None<&W>()) });
    buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Option<&W>>(None<&W>()) });
    { let d = D { xs: &xs }; destroy d; };
    let k = 0;
    loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Option<&W>>(None<&W>()) }); k = add[pa](k, 1); } else { break } };
    let b = buf_at<W>[pa](&xs, 1usize);
    let v = lk.with_lock(&(*b).m, |p: &mut Option<&W>| -> Int { match *p { Some(r) => r.i, None => 0 } });
    destroy xs;
    v
}
