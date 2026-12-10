// corpus.md §5.S.2 R-frozen-dyn-call-through-borrow ❌ R-Loan: a `dyn` box called through a shared borrow after `replace` wrote the box; a call through a borrow is a use of it
// `replace(&mut d, …)` writes `d` and ends `r`'s loan of it (R-Loan clause 15), so `r()` is R-Loan. Unchecked, the call reads the box through `r` (`dyn_closure`), and its walk of `r` meets `d` written after `r` was taken (decision 7102): frozen-referent. Before 7102 the box was read with `peek`, which walks from no frozen zone, and the call ran the new closure, value 9.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main[al: Alloc, fr: Free]() -> Int {
    let d = dyn[al] || -> Int { 3 };
    let r = &d;
    let old = replace(&mut d, dyn[al] || -> Int { 9 });
    destroy[fr] old;
    let n = r();
    destroy[fr] d;
    n
}
