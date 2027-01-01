// corpus.md §5.T R-shape-payload-element-after-push ❌ R-Loan: an element borrow of a payload's `Buf` used after a push through the payload borrow
// A-shape-payload-push-in-place's neighbour: `w` keeps its variant node across `buf_push`, but `e`, an element borrow taken through it, depends on the same node and is no writer of the push, so the push retires it (R-ShapeStable clauses 5 and 7). Its loan refines `&*w`, whose place the push writes, so the push ends it and R-Loan reports the read first (decision 10050). Run unchecked, the push moves the storage and `*e` reads the freed allocation.
//~ ERROR R-Loan @15
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
enum State: destruct { Idle, InWord(Buf<u8>[home]) }
fn main[Alloc: Alloc, Free: Free, p: Panic]() -> u8 {
    let st = InWord(buf_with_capacity<u8>[Alloc](1usize));
    let r = match &mut st {
        Idle => 0u8,
        InWord(w) => {
            buf_push<u8>[Alloc](w, 1u8);
            let e = buf_ref_checked<u8>[p](&*w, 0usize);
            buf_push<u8>[Alloc](w, 2u8);
            *e
        },
    } on_abort {
        destroy st;
    };
    destroy st;
    r
}
