// corpus.md §5.L.4 R-store-keep-generic-mutex-grow ❌ R-ShapeStable: a generic `tie<T>` handed `&Buf<T>` performs a `keep` op on two of its elements, whose clause stores one into the other's `Mutex`; the caller then grows the buffer and reads the stored borrow
// `tie` cannot see a `Mutex` in `T`, but `link`'s clause, for `T = W`, can: an `&T` handed to an op declaring a `keep` parameter may be stored into (R-Store clauses 5, 14), so `tie`'s exit finds a borrow into a shape of `*xs` left in it (R-ShapeStable clause 6). The caller knows `h`'s clauses, which lend nothing of `lk`, so the read under it is no R-Loan (R-HandOut clause 3, decision 17136). Hole 12778, decision 13030. Unchecked, `raw` fires at the read.
//~ ERROR R-ShapeStable @10
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Option<&W>] }
fn link_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Option<&W>| -> Unit { *p = Some<&W>(a) }) }
effect Link<T> { tail op link(a: keep &T, b: keep &T) -> Unit; }
handler LinkW[lk: Lock] for Link<W> shared { tail link(a: &W, b: &W) { link_w[lk](a, b) } }
fn tie<T>[l: Link<T> shared, pa: Panic](xs: &Buf<T>[_]) -> Unit { l.link(buf_at<T>[pa](xs, 0usize), buf_at<T>[pa](xs, 1usize)); }
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    with h = LinkW[lk] {
        let xs: Buf<W>[_] = buf_new<W>[al]();
        buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Option<&W>>(None<&W>()) });
        buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Option<&W>>(None<&W>()) });
        tie<W>[h, pa](&xs);
        let k = 0;
        loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Option<&W>>(None<&W>()) }); k = add[pa](k, 1); } else { break } };
        let b = buf_at<W>[pa](&xs, 1usize);
        let v = lk.with_lock(&(*b).m, |p: &mut Option<&W>| -> Int { match *p { Some(r) => r.i, None => 0 } });
        destroy xs;
        v
    }
}
