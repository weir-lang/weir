// corpus.md §5.T A-shape-canon-other-param-receiver ✅ R-ShapeStable clause 12: `K: canon(KRef2<T>)` whose op lends only its receiver leaves `T` closed, so `kid`'s result, borrowing `kk`'s referent, outlives the pushes into `outer` (value 7)
// `k_ref` declares `-> &{__self} Int` and returns `&__self.z`; no argument naming `T` is lent, as for std's `Iterator<T>` and `Fn(&T)` bounds (decision 13050).
//~ OUTCOME value 7
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tn: forget { k: Int }
struct Kz: forget { z: Int }
effect KRef2<Self_, A> { tail op k_ref(__self: &Self_, a: &A) -> &{__self} Int; }
handler KRefKz for KRef2<Kz, Tn> shared { tail k_ref(__self: &Kz, a: &Tn) { &__self.z } }
canon KRef2<Kz, Tn> = KRefKz;
fn kid<T: owned, K: canon(KRef2<T>)>(kk: &K, xs: &Buf<T>, i: usize) -> &{kk} Int requires i < xs.len {
    with k = canon KRef2<K, T> { k.k_ref(kk, buf_ref<T>(xs, i)) }
}
fn main[a: Alloc, f: Free]() -> Int {
    let kz = Kz { z: 7 };
    let outer = buf_new<Tn>[a]();
    buf_push<Tn>[a](&mut outer, Tn { k: 1 });
    let n = if 0usize < outer.len {
        let r = kid<Tn, Kz>(&kz, &outer, 0usize);
        buf_push<Tn>[a](&mut outer, Tn { k: 3 });
        buf_push<Tn>[a](&mut outer, Tn { k: 4 });
        buf_push<Tn>[a](&mut outer, Tn { k: 5 });
        *r
    } else { 0 };
    destroy[f] outer;
    n
}
