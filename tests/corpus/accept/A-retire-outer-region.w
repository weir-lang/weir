// corpus.md §5.K.12 A-retire-outer-region ✅ R-Escape

// As R-retire-inner-region with `a` bound before the block and destroyed after the buffer `v` holding its box (`value ()`).
//~ OUTCOME value ()
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct N: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Unit {
    let a = arena[al]();
    let v = buf_with_capacity<Box[a] N>[al](1usize);
    {
        let x = with a { new[a.alloc] N { x: 1 } };
        buf_push<Box[a] N>[al](&mut v, x)
    };
    destroy[fr] v;
    destroy a
}
