// corpus.md §5.T R-shape-generic-bridge-reflect ❌ R-Escape: R-ShapeStable clause 12, a type parameter with a `reflect` bound is not closed, so a result a field loop lends out of an element stays tied to the elements' shape
// `kid`'s field loop over `T: reflect struct(KRef)` lends an `&Int` out of a field of a `T`; the call ties `r` to `outer`'s elements (R-Escape at the read), and the loop's result is wider than its declared `{xs[i]}` (R-Escape at the body's end); the unchecked run reads a slot `realloc_raw` moved (decision 10061).
//~ ERROR R-Escape @16
//~ ERROR R-Escape @27
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tn: forget { k: Int }
effect KRef<Self_> { tail op k_ref(__self: &Self_) -> &{__self} Int; }
handler KRefInt for KRef<Int> shared { tail k_ref(__self: &Int) { __self } }
canon KRef<Int> = KRefInt;
fn kid<T: owned reflect struct(KRef)>(xs: &Buf<T>, i: usize) -> &{xs[i]} Int requires i < xs.len {
    let x = buf_ref<T>(xs, i);
    comptime for f in fields<T>() {
        return with h = canon KRef<f> { h.k_ref(&(*x).[f]) };
    };
    loop {}
}
fn main[a: Alloc, f: Free]() -> Int {
    let outer = buf_new<Tn>[a]();
    buf_push<Tn>[a](&mut outer, Tn { k: 1 });
    let n = if 0usize < outer.len {
        let r = kid<Tn>(&outer, 0usize);
        buf_push<Tn>[a](&mut outer, Tn { k: 3 });
        buf_push<Tn>[a](&mut outer, Tn { k: 4 });
        buf_push<Tn>[a](&mut outer, Tn { k: 5 });
        buf_push<Tn>[a](&mut outer, Tn { k: 6 });
        *r
    } else { 0 };
    destroy[f] outer;
    n
}
