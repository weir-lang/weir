// corpus.md §5.K.12 R-retire-inner-ref ❌ R-Escape

// As R-retire-inner-region with a `Ref` into an arena bound inside the block: `let v = { let p = arena(); let w = Buf::<Ref[p] N>; w.push(alloc_ref(p, N { x: 1 })); w }`; the block's value names region `p`, which ends with it.
//~ ERROR R-Escape @12
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct N: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Unit {
    let v = {
        let p = arena[al]();
        let w = buf_with_capacity<Ref[p] N>[al](1usize);
        let r = alloc_ref(p, N { x: 1 }); buf_push<Ref[p] N>[al](&mut w, r);
        w
    };
    destroy[fr] v
}
