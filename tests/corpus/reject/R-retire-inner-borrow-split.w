// corpus.md §5.K.14 R-retire-inner-borrow-split ❌ R-Escape

// R-retire-inner-borrow over several lines: `v`, which outlives the block, holds a borrow of `x`, bound inside it; the block's end reports it once, at the `buf_push` that stored the borrow, not at the block's end.
//~ ERROR R-Escape @11
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct B: forget { r: &Int }
fn main[al: Alloc, fr: Free]() -> Unit {
    let v = buf_with_capacity<B>[al](1usize);
    {
        let x = 1;
        buf_push<B>[al](&mut v, B { r: &x })
    };
    destroy[fr] v
}
//| struct B: forget { r: &Int }
//| fn main() with Alloc {
//|     let v: Buf<B> = Buf::with_capacity(1);
//|     {
//|         let x = 1;
//|         v.push(B { r: &x })
//|     }
//| }
