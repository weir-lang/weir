// corpus.md §5.W.4 R-buf-pwc-arena-heap-box ❌ R-TypeBound: `buf_push_within_capacity` puts a heap box in an arena `Buf`
// The `Buf`'s glue would reclaim the box with the arena's `Free[a]`: the callee writes its `T` into raw storage in `a`, so `T`'s undeclared `drops` bound is checked against `Free[a]` alone (decision 618).
//~ ERROR R-TypeBound @12
//~ UNCHECKED violation ambient
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push_within_capacity as buf_push_within_capacity};
struct P: forget { n: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = with a {
        let v = buf_with_capacity<Box[heap] P>[a.alloc](2usize);
        let bx = new[al] P { n: 7 };
        if v.len < v.cap { buf_push_within_capacity<Box[heap] P>(&mut v, bx) } else { destroy bx };
        let n = v.len;
        destroy v;
        n
    };
    destroy a;
    wrap<usize, Int>(r)
}
