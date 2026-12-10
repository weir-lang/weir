// corpus.md §5.L.4 R-store-keep-generic-mutex-third-mut ❌ R-ShapeStable, R-Store, R-Loan: R-store-keep-generic-mutex-grow with a third op parameter `c: &mut Option<&Int>`, so the perform crosses its arguments through a writable one too
// The crossing is made (`OpResult::args`), and still the store that matters lands behind `&T`, which `tie` now judges writable (R-Store clauses 5, 14): R-ShapeStable at its exit, and R-Store for `&mut o`, which the crossing hands every argument `tie` may write through. The read under `lk` is R-Loan, as in R-store-keep-generic-mutex-grow. Decision 12926's probe k04, decision 13030. Unchecked, `raw` fires at the read.
//~ ERROR R-ShapeStable @12
//~ ERROR R-Store @14
//~ ERROR R-Loan @25
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::get_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Option<&W>] }
fn link_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Option<&W>| -> Unit { *p = Some<&W>(a) }) }
effect Link<T> { tail op link(a: keep &T, b: keep &T, c: &mut Option<&Int>) -> Unit; }
handler LinkW[lk: Lock] for Link<W> shared { tail link(a: &W, b: &W, _c: &mut Option<&Int>) { link_w[lk](a, b) } }
fn tie<T>[l: Link<T> shared, pa: Panic](xs: &Buf<T>[_]) -> Unit {
    let o: Option<&Int> = None<&Int>();
    l.link(buf_at<T>[pa](xs, 0usize), buf_at<T>[pa](xs, 1usize), &mut o);
}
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
