// corpus.md §5.T R-shape-canon-other-param ❌ R-Escape: R-ShapeStable clause 12, a type parameter another parameter's `canon` bound lends out of is not closed, so a result lent out of an element through that bound stays tied to the elements' shape
// `K: canon(KRef2<T>)` has `k_ref` lend its argument `a: &A`, at `A = T`: `kid` lends an `&Int` out of a `T` with `T: owned`, no bound of its own and no capability parameter naming it. The call ties `r` to `outer`'s elements, and the unchecked run reads a slot `realloc_raw` moved (decision 13050; round r12676's p24).
//~ ERROR R-Escape @23
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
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
    let outer = buf_with_capacity<Tn>[a](1usize);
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
