// corpus.md §5.T R-shape-canon-other-param-loop ❌ R-Escape: R-ShapeStable clause 12, R-shape-canon-other-param with the pushes in a `loop`: the tie the call took before the loop holds through its passes, and its note with it
// The loop's fixpoint drops and remakes the facts of the nodes its passes make, never those of the nodes before it (`NodeFacts::retain_below`), so the note on `outer`'s variant survives to the read; pinned in tests/cli.rs (decision 13050).
//~ ERROR R-Escape @22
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
        let j = 0;
        loop { if j == 3 { break } else { () }; buf_push<Tn>[a](&mut outer, Tn { k: j }); j = j +% 1 };
        *r
    } else { 0 };
    destroy[f] outer;
    n
}
