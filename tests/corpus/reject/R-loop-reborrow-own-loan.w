// corpus.md §5.L.3 R-loop-reborrow-own-loan ❌ R-Loan, R-Escape: `s = &mut *q` in a loop takes its loan through the previous iteration's, the same loan node; the write `*q` still ends `w`'s loan `&y` whether the loop settles in two passes, three, or from a warm start

// `q` may be `s`, which points to `y` in the first iteration, so `*q = 5` writes `y` while `w = &y` is live (R-Loan at `*w`); `s` reborrows `t`'s element, which the iteration's end drops (R-Escape). `two` settles in two passes; `three` is `two` with a chain `p2 = p1; p1 = &mut y3` that takes a third; `warm` runs `two`'s loop inside a closure, checked again in each pass of an outer loop from its previous fixpoint (decision 564). Before decision 700 the loan of `&mut *q` counted itself among the loans it refines once a pass ran with `s` holding it, so it was never `q`'s own loan and `y` dropped out of the write's place, and the loop's stability did not look at loans: `two` reported R-Loan, `three` and `warm` did not.
//~ ERROR R-Loan @20
//~ ERROR R-Escape @23
//~ ERROR R-Loan @45
//~ ERROR R-Escape @48
//~ ERROR R-Loan @66
//~ ERROR R-Escape @69
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut_checked};
fn two[a: Alloc, fr: Free, pn: Panic]() -> Int {
    let b = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut b, 1);
    let y = 0;
    let s = &mut y;
    let j = 0u32;
    loop {
        let t = buf_mut_checked<Int>[pn](&mut b, 0usize);
        let w = &y;
        let q = if j < 1u32 { s } else { t };
        *q = 5;
        let z = *w;
        s = &mut *q;
        if j < 1u32 { j = add_proved(j, 1u32) } else { break }
    };
    destroy[fr] b;
    1
}
fn three[a: Alloc, fr: Free, pn: Panic]() -> Int {
    let b = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut b, 1);
    let y = 0;
    let y1 = 0;
    let y2 = 0;
    let y3 = 0;
    let p1 = &mut y1;
    let p2 = &mut y2;
    let s = &mut y;
    let j = 0u32;
    loop {
        p2 = p1;
        p1 = &mut y3;
        let t = buf_mut_checked<Int>[pn](&mut b, 0usize);
        let w = &y;
        let q = if j < 1u32 { s } else { t };
        *q = 5;
        let z = *w;
        s = &mut *q;
        if j < 1u32 { j = add_proved(j, 1u32) } else { break }
    };
    destroy[fr] b;
    1
}
fn warm[a: Alloc, fr: Free, pn: Panic]() -> Int {
    let i = 0u32;
    let b = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut b, 1);
    loop {
        let f = || -> Unit {
            let y = 0;
            let s = &mut y;
            let j = 0u32;
            loop {
                let t = buf_mut_checked<Int>[pn](&mut b, 0usize);
                let w = &y;
                let q = if j < 1u32 { s } else { t };
                *q = 5;
                let z = *w;
                s = &mut *q;
                if j < 1u32 { j = add_proved(j, 1u32) } else { break }
            };
        };
        f();
        if i < 1u32 { i = add_proved(i, 1u32) } else { break }
    };
    destroy[fr] b;
    1
}
fn main[a: Alloc, fr: Free, pn: Panic]() -> Int {
    let x = two[a, fr, pn]();
    let y = three[a, fr, pn]();
    warm[a, fr, pn]()
}
