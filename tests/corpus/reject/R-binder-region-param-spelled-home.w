// corpus.md §5.V R-binder-region-param-spelled-home ❌ W-Name A region parameter spelled `home`: its capability list's `Alloc[home]` read as the reserved `home`, not the binder, and was accepted (decision 3790)
//~ ERROR W-Name @4
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
fn churn<home: region>[a: Alloc[home], f: Free[home]](n: usize) -> Unit {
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
