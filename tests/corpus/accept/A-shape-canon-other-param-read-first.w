// corpus.md §5.T A-shape-canon-other-param-read-first ✅ R-ShapeStable clause 12: R-shape-canon-other-param with the result read before the pushes, so the shape it is tied to is still the one it was taken in (value 1)
// The tie a `canon` bound lending out of a `T` makes orders the read before the growth; it refuses no read made in time (decision 13050).
//~ OUTCOME value 1
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tn: forget { k: Int }
struct Kz: forget { z: Int }
effect KRef2<Self_, A> { tail op k_ref(__self: &Self_, a: &A) -> &{a} Int; }
handler KRefKz for KRef2<Kz, Tn> shared { tail k_ref(__self: &Kz, a: &Tn) { &a.k } }
canon KRef2<Kz, Tn> = KRefKz;
fn kid<T: owned, K: canon(KRef2<T>)>(kk: &K, xs: &Buf<T>, i: usize) -> &{xs[i]} Int requires i < xs.len {
    with k = canon KRef2<K, T> { k.k_ref(kk, buf_ref<T>(xs, i)) }
}
fn main[a: Alloc, f: Free]() -> Int {
    let kz = Kz { z: 0 };
    let outer = buf_new<Tn>[a]();
    buf_push<Tn>[a](&mut outer, Tn { k: 1 });
    let n = if 0usize < outer.len {
        let r = kid<Tn, Kz>(&kz, &outer, 0usize);
        let m = *r;
        buf_push<Tn>[a](&mut outer, Tn { k: 3 });
        buf_push<Tn>[a](&mut outer, Tn { k: 4 });
        buf_push<Tn>[a](&mut outer, Tn { k: 5 });
        m
    } else { 0 };
    destroy[f] outer;
    n
}
