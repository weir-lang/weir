// corpus.md §5.E R-retire-reclaim-live-borrow ❌ R-Escape: destroying a buffer destroys the box pushed into it while `p` still borrows into it
// `p` borrows the box's payload; pushing the box moves it into the buffer `v` and `destroy v` runs its glue, so the read of `*p` after it reads freed storage. The rule that protects it is the move's: `p` depends on `bx`, moved by the push (R-Escape); run unchecked, the box is gone at the read.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct N: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let v = buf_with_capacity<Box[heap] N>[al](2usize);
    let bx = new[al] N { x: 1 };
    let p = &(*bx).x;
    buf_push<Box[heap] N>[al](&mut v, bx);
    destroy[fr] v;
    let y = *p;
    y
}
//| let p = &bx.x;
//| v.push(bx);
//| destroy v;
//| let y = *p;
