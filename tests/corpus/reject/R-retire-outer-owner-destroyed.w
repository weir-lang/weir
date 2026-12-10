// corpus.md §5.L.10 R-retire-outer-owner-destroyed ❌ R-Escape

// The buffer `v` holds the box in arena `a` until it is destroyed: destroying `a` first releases the region under the box (region-liveness monitor), and `destroy v` is the use that reaches it.
//~ ERROR R-Escape @16
//~ UNCHECKED violation region-liveness
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct N: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Unit {
    let a = arena[al]();
    let v = buf_with_capacity<Box[a] N>[al](1usize);
    {
        let x = with a { new[a.alloc] N { x: 1 } };
        buf_push<Box[a] N>[al](&mut v, x);
        destroy a
    };
    destroy[fr] v
}
//| fn main() with Alloc {
//|     let a = arena();
//|     let v: Buf<Box<N> in a> = Buf::with_capacity(1);
//|     {
//|         v.push(with a { new N { x: 1 } });
//|         destroy a
//|     }
