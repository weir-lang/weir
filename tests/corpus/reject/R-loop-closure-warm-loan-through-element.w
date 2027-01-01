// corpus.md §5.K.57 R-loop-closure-warm-loan-through-element ❌ R-Loan, R-Escape: a closure's inner loop, warm-started in the outer loop's second pass, does not take the loan `&mut *t` its head holds as taken through the next iteration's element loan
// `s = &mut *t` is taken through the element loan `buf_mut_checked` makes in the body, a node made in each iteration (R-Escape where the iteration ends). The warm start (decision 688) carries the loan with the loans it refines cut to the nodes declared before the loop, as a pass's undo cuts them, so `**qq`, which may be the head's `s` or the new `t`, still writes the element and ends `u`'s loan `&*t`, as in a cold check of the closure. (kills `delete field via from struct super::loans::Loan expression in HeadState::of`)
//~ ERROR R-Loan @20
//~ ERROR R-Loan @22
//~ ERROR R-Escape @23
//~ ERROR R-Loan @23
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut_checked};
fn g[a: Alloc, fr: Free, pn: Panic](p: &mut Int) -> Int {
    let i = 0u32;
    let b = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut b, 1);
    let k = 0;
    loop {
        let f = || -> Unit {
            let s = p;
            let j = 0u32;
            loop {
                let t = buf_mut_checked<Int>[pn](&mut b, 0usize);
                let u = &*t;
                let qq = if j < 1u32 { &mut s } else { &mut t };
                **qq = 5;
                k = *u;
                s = &mut *t;
                if j < 1u32 { j = add_proved(j, 1u32) } else { break }
            };
        };
        f();
        if i < 1u32 { i = add_proved(i, 1u32) } else { break }
    };
    destroy[fr] b;
    k
}
fn main[a: Alloc, fr: Free, pn: Panic]() -> Int {
    let x = 1;
    g[a, fr, pn](&mut x)
}
