// corpus.md §5.T R-shape-canon-other-param-tied-anyway ❌ R-Escape: R-ShapeStable clause 12, an element `Wr<T>` holding an `Int` of its own beside the `T`: `kid`'s `&Int` result may point into an element whatever `T` is, so the call ties it with `T` closed, and the lending bound adds no note
// The base refused it alike; the note of decision 13050 is for a tie only the lending bound makes, and tests/cli.rs pins its absence here.
//~ ERROR R-Escape @24
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tn: forget { k: Int }
struct Kz: forget { z: Int }
struct Wr<X>: forget { w: X, n: Int }
effect KRef2<Self_, A> { tail op k_ref(__self: &Self_, a: &A) -> &{a} Int; }
handler KRefKz for KRef2<Kz, Wr<Tn>> shared { tail k_ref(__self: &Kz, a: &Wr<Tn>) { &a.n } }
canon KRef2<Kz, Wr<Tn>> = KRefKz;
fn kid<T: owned, K: canon(KRef2<Wr<T>>)>(kk: &K, xs: &Buf<Wr<T>>, i: usize) -> &{xs[i]} Int requires i < xs.len {
    with k = canon KRef2<K, Wr<T>> { k.k_ref(kk, buf_ref<Wr<T>>(xs, i)) }
}
fn main[a: Alloc, f: Free]() -> Int {
    let kz = Kz { z: 0 };
    let outer = buf_new<Wr<Tn>>[a]();
    buf_push<Wr<Tn>>[a](&mut outer, Wr<Tn> { w: Tn { k: 1 }, n: 2 });
    let n = if 0usize < outer.len {
        let r = kid<Tn, Kz>(&kz, &outer, 0usize);
        buf_push<Wr<Tn>>[a](&mut outer, Wr<Tn> { w: Tn { k: 3 }, n: 4 });
        buf_push<Wr<Tn>>[a](&mut outer, Wr<Tn> { w: Tn { k: 5 }, n: 6 });
        buf_push<Wr<Tn>>[a](&mut outer, Wr<Tn> { w: Tn { k: 7 }, n: 8 });
        *r
    } else { 0 };
    destroy[f] outer;
    n
}
