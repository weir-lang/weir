// corpus.md §5.K.203 A-loop-closure-site-loan-behind ✅ R-Loan × loop fixpoint (decision 59): a loan taken before a loop at a closure's borrow site, retaken by the closure run inside the loop through a call result's loan, gains the body's storage as `behind`, which the head's loans cut, so the loop reaches its fixpoint
// `f`'s `&*q` is first taken at `f(&y)`, before the loop, so its loan node is below the loop's. Inside, `f(w)` runs the same site through `w`, the loan `peek` hands out from behind `m`'s `&mut`, whose `behind` is the body's `x`: the outer loan's `behind` grows by a node each pass rolls back. The head compares loans cut to the outer nodes (`HeadState::loans`), as the pass's undo cuts them. Value 4.
//~ OUTCOME value 4
fn peek(r: &mut &mut Int) -> &Int { &**r }
fn main() -> Int {
    let y = 2;
    let f = |q: &Int| -> Int { let r = &*q; *r };
    let s = f(&y);
    let i = 0;
    loop {
        if i < 2 {
            i = i +% 1;
            let x = 1;
            let m = &mut x;
            let w = peek(&mut m);
            s = s +% f(w);
        } else { break }
    };
    s
}
