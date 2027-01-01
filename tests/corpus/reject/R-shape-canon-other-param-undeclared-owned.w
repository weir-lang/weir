// corpus.md §5.T R-shape-canon-other-param-undeclared-owned ❌ R-Escape: R-ShapeStable clause 12, R-shape-canon-other-param with the op's result undeclared (`-> &Int`) and `T: owned`: an undeclared result may borrow any argument, so the bound lends out of the `T`
// `kid` declares `-> &{kk, xs[i]} Int`; the base accepted it and its unchecked run read a slot `realloc_raw` moved (decision 13050; route p2-undecl-grow-main of spikes/r13000-canon/routes.py).
//~ ERROR R-Escape @25
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::pop as buf_pop, Buf::clear as buf_clear};
struct Tn: forget { k: Int }
struct Kz: forget { z: Int }
struct Wr<X>: forget { w: X }
struct Rf<X>: forget { p: X }
effect KRef2<Self_, A> { tail op k_ref(__self: &Self_, a: &A) -> &Int; }
handler KH for KRef2<Kz, Tn> shared { tail k_ref(__self: &Kz, a: &Tn) { &a.k } }
canon KRef2<Kz, Tn> = KH;
fn kid<T: owned, K: canon(KRef2<T>)>(kk: &K, xs: &Buf<T>, i: usize) -> &{kk, xs[i]} Int requires i < xs.len {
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
