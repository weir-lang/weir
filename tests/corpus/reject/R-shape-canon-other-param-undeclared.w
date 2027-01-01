// corpus.md §5.T R-shape-canon-other-param-undeclared ❌ R-Escape: R-ShapeStable clause 12, R-shape-canon-other-param with the op's result undeclared (`-> &Int`): it may borrow any argument of the perform site's frame, so the bound lends out of the `T` all the same
// `kid` declares `-> &{kk, xs[i]} Int`; restricting only declared origins would not close the bridge (decision 12929's b03; decision 13050).
//~ ERROR R-Escape @24
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tn: forget { k: Int, r: &Int }
struct Kz: forget { z: Int }
effect KRef2<Self_, A> { tail op k_ref(__self: &Self_, a: &A) -> &Int; }
handler KRefKz for KRef2<Kz, Tn> shared { tail k_ref(__self: &Kz, a: &Tn) { &a.k } }
canon KRef2<Kz, Tn> = KRefKz;
fn kid<T, K: canon(KRef2<T>)>(kk: &K, xs: &Buf<T>, i: usize) -> &{kk, xs[i]} Int requires i < xs.len {
    with k = canon KRef2<K, T> { k.k_ref(kk, buf_ref<T>(xs, i)) }
}
fn main[a: Alloc, f: Free]() -> Int {
    let z = 7;
    let kz = Kz { z: 0 };
    let outer = buf_new<Tn>[a]();
    buf_push<Tn>[a](&mut outer, Tn { k: 1, r: &z });
    let n = if 0usize < outer.len {
        let r = kid<Tn, Kz>(&kz, &outer, 0usize);
        buf_push<Tn>[a](&mut outer, Tn { k: 3, r: &z });
        buf_push<Tn>[a](&mut outer, Tn { k: 4, r: &z });
        buf_push<Tn>[a](&mut outer, Tn { k: 5, r: &z });
        *r
    } else { 0 };
    destroy[f] outer;
    n
}
