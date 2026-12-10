// corpus.md §5.E R-retire-row-outer-dep ❌ R-Escape
// `keep` pushes a `G` borrowing `*x`, what its borrow parameter points at, into the buffer behind its `&mut` parameter; the call hands `v` what `x` points at, `a`, which ends before `destroy v` runs `G`'s glue (R-Store clause 4, R-Escape at the call).
//~ UNCHECKED violation borrow-liveness

// --- shared setup ---
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct G: destruct { r: &Int } drop { let x = *self.r; event("g") }
// --- case ---
//~ ERROR R-Escape @15
fn keep[al: Alloc](v: &mut Buf<G>, x: &Int) -> Unit { buf_push<G>[al](v, G { r: x }) }
fn main[al: Alloc, fr: Free]() -> Unit {
    let v = buf_with_capacity<G>[al](1usize);
    {
        let a = 5;
        keep[al](&mut v, &a)
    };
    destroy[fr] v
}
//| fn keep(v: &mut Buf<G>, x: &Int) with Alloc { v.push(G { r: x }) }
