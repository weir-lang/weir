// corpus.md §5.K.13 A-retire-outer-borrow ✅ R-Escape

// As R-retire-inner-borrow with `x` bound before the block that pushes its borrow into the buffer `v`, so `x` outlives `v` (`value ()`).
//~ OUTCOME value ()
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct B: forget { r: &Int }
fn main[al: Alloc, fr: Free]() -> Unit {
    let v = buf_with_capacity<B>[al](1usize);
    let x = 1;
    { buf_push<B>[al](&mut v, B { r: &x }) };
    destroy[fr] v
}
