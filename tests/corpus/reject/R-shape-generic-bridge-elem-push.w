// corpus.md §5.T R-shape-generic-bridge-elem-push ❌ R-Escape: R-ShapeStable clause 12, a type parameter a capability parameter names is not closed, so a result its capability lends out of an element stays tied to the elements' shape
// `kid`'s capability `KRef<T>` lends an `&Int` out of a `T`, so `T` is not closed and the call ties `r` to `outer`'s elements (clauses 7, 10); read after three pushes it reads a slot `realloc_raw` moved, which the unchecked run reports (decision 10061).
//~ ERROR R-Escape @21
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tn: forget { k: Int }
effect KRef<Self_> { tail op k_ref(__self: &Self_) -> &{__self} Int; }
handler KRefTn for KRef<Tn> shared { tail k_ref(__self: &Tn) { &__self.k } }
canon KRef<Tn> = KRefTn;
fn kid<T: owned>[k: KRef<T>](xs: &Buf<T>, i: usize) -> &{xs[i]} Int requires i < xs.len {
    k.k_ref(buf_ref<T>(xs, i))
}
fn main[a: Alloc, f: Free]() -> Int {
    let outer = buf_with_capacity<Tn>[a](1usize);
    buf_push<Tn>[a](&mut outer, Tn { k: 1 });
    let n = if 0usize < outer.len {
        let r = with h = canon KRef<Tn> { kid<Tn>[h](&outer, 0usize) };
        buf_push<Tn>[a](&mut outer, Tn { k: 3 });
        buf_push<Tn>[a](&mut outer, Tn { k: 4 });
        buf_push<Tn>[a](&mut outer, Tn { k: 5 });
        *r
    } else { 0 };
    destroy[f] outer;
    n
}
