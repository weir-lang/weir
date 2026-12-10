// corpus.md §5.K.33 R-element-mut-closure-write-ends-sibling ❌ R-Loan: a closure writing through element 0 of `&mut`s, called by name, ends the exclusive loan of element 1, as the same write at the call does
// `x` and `y` borrow elements 0 and 1 of `v: Buf<&mut Int>`. The body of `c` runs at `c()` (decision 740), so `**x = 5` is the write it is written as there. What an element borrows is what `v` holds, `p` and `q` alike, so `**x` may write `q`, which `y` reaches through its element: the write ends `y`'s loan (Known gaps "Element pointees"). The same two writes without the closure are R-Loan too. Was accepted while the body was summarised at the literal, whose write did not reach the call. Static only (`**x` writes `p`, `**y` writes `q`).
//~ ERROR R-Loan @15
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::get_mut_checked as buf_mut_checked};
fn main[a: Alloc, f: Free, pn: Panic]() -> Int {
    let p = 1;
    let q = 2;
    let v = buf_with_capacity<&mut Int>[a](2usize);
    buf_push<&mut Int>[a](&mut v, &mut p);
    buf_push<&mut Int>[a](&mut v, &mut q);
    let x = buf_mut_checked<&mut Int>[pn](&mut v, 0usize);
    let y = buf_mut_checked<&mut Int>[pn](&mut v, 1usize);
    let c = || -> Unit { **x = 5; };
    c();
    **y = 6;
    destroy[f] v;
    p +% q
}
