// corpus.md §5.E R-retire-row-generic-pop-borrow ❌ R-Escape
// A generic `move_last` pops its buffer argument's last element into the buffer behind its `&mut` parameter; with `a` bound in the block that ends before `destroy d`, the popped `G` borrows `a`, which the call hands `d` as what the moved buffer's elements borrow (R-Store clause 4, R-Escape at the call).
//~ UNCHECKED violation borrow-liveness

// --- shared setup ---
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
struct G: destruct { r: &Int } drop { let x = *self.r; event("g") }
fn move_last<T: drops {f}>[al: Alloc, f: Free](dst: &mut Buf<T>, v: Buf<T>) -> Unit {
    match buf_pop<T>(&mut v) {
        Some(x) => buf_push<T>[al](dst, x),
        None => (),
    };
    destroy[f] v
}
// --- case ---
//~ ERROR R-Escape @23
fn main[al: Alloc, fr: Free]() -> Unit {
    let d = buf_with_capacity<G>[al](1usize);
    {
        let a = 5;
        let v = buf_with_capacity<G>[al](1usize);
        buf_push<G>[al](&mut v, G { r: &a });
        move_last<G>[al, fr](&mut d, v)
    };
    destroy[fr] d
}
