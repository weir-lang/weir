// corpus.md §5.K.12 R-retire-inner-region ❌ R-Escape

// `let v = { let a = arena(); let w = Buf::<Box[a] N>; w.push(with a { new[a.alloc] N { x: 1 } }); w }`: the block's value names region `a`, which ends with it, so the block's end releases `a` under the box `w` holds (region-liveness monitor).
//~ ERROR R-Escape @14
//~ UNCHECKED violation region-liveness
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct N: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Unit {
    let v = {
        let a = arena[al]();
        let w = buf_with_capacity<Box[a] N>[al](1usize);
        let x = with a { new[a.alloc] N { x: 1 } };
        buf_push<Box[a] N>[al](&mut w, x);
        w
    };
    destroy[fr] v
}
