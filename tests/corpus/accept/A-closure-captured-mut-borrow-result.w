// corpus.md §5.K.48 A-closure-captured-mut-borrow-result ✅ R-Loan: a closure returning a reborrow of a captured `&mut` takes no new loan at its call (value 2)
// (kills `src/check/calls.rs:1356:28: replace match guard cap.to_outer.get(o).is_none() with true in Checker<'p>::check_closure`) a loan the closure captured is the enclosing code's own; only a loan its body takes of a capture is taken again at each call, so `f()` takes no new loan of `a` beside `r`'s.
//~ OUTCOME value 2
fn main() -> Int {
    let a = 1;
    let r = &mut a;
    let f = || -> &Int { &*r };
    let p = f();
    *p +% 1
}
