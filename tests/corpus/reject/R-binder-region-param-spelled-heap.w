// corpus.md §5.V R-binder-region-param-spelled-heap ❌ W-Name, R-Home: a region parameter spelled `heap`: `Alloc[heap]` reads as the root's heap, so before decision 3790 only the call handing an arena's capabilities was blamed (R-Home @12); W-Name now blames the binder too
//~ ERROR W-Name @5
//~ ERROR R-Home @12
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
fn churn<heap: region>[a: Alloc[heap], f: Free[heap]](n: usize) -> Unit {
    let v = buf_with_capacity<u8>[a](n);
    buf_push<u8>[a](&mut v, 1u8);
    destroy v
}
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a { churn[a.alloc, a.free](2usize) };
    churn[al, fr](2usize);
    0
}
