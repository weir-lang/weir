// corpus.md §5.K.13 R-retire-inner-borrow ❌ R-Escape

// `let x = 1; buf_push(&mut v, B { r: &x })` inside a block: the buffer `v` outlives the block and holds a borrow of `x`, which ends with it.
//~ ERROR R-Escape @9
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct B: forget { r: &Int }
fn main[al: Alloc, fr: Free]() -> Unit {
    let v = buf_with_capacity<B>[al](1usize);
    { let x = 1; buf_push<B>[al](&mut v, B { r: &x }) };
    destroy[fr] v
}
