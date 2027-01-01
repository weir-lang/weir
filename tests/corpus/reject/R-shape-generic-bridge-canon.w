// corpus.md §5.T R-shape-generic-bridge-canon ❌ R-Escape: R-ShapeStable clause 12, a type parameter with a `canon` bound is not closed, so a result its canonical handler lends out of an element stays tied to the elements' shape
// `T: canon(KRef)` installs `canon KRef<T>` in `kid`, which lends an `&Int` out of a `T` with no capability parameter naming `T`; the call ties `r` to `outer`'s elements, and the unchecked run reads a slot `realloc_raw` moved (decision 10061).
//~ ERROR R-Escape @21
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tn: forget { k: Int }
effect KRef<Self_> { tail op k_ref(__self: &Self_) -> &{__self} Int; }
handler KRefTn for KRef<Tn> shared { tail k_ref(__self: &Tn) { &__self.k } }
canon KRef<Tn> = KRefTn;
fn kid<T: owned canon(KRef)>(xs: &Buf<T>, i: usize) -> &{xs[i]} Int requires i < xs.len {
    with k = canon KRef<T> { k.k_ref(buf_ref<T>(xs, i)) }
}
fn main[a: Alloc, f: Free]() -> Int {
    let outer = buf_with_capacity<Tn>[a](1usize);
    buf_push<Tn>[a](&mut outer, Tn { k: 1 });
    let n = if 0usize < outer.len {
        let r = kid<Tn>(&outer, 0usize);
        buf_push<Tn>[a](&mut outer, Tn { k: 3 });
        buf_push<Tn>[a](&mut outer, Tn { k: 4 });
        buf_push<Tn>[a](&mut outer, Tn { k: 5 });
        *r
    } else { 0 };
    destroy[f] outer;
    n
}
