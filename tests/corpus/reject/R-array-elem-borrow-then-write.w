// corpus.md §5.W.25 R-array-elem-borrow-then-write ❌ R-Loan: an element borrow lends the whole array, so `&mut xs` for another element ends it while it is still used; disjoint element borrows are deferred (decision 4352)
// `r` borrows element 0; `array_replace(&mut xs, 1usize, 5)` writes element 1, which a disjoint-element analysis would allow, but the loan is of `xs`.
//~ ERROR R-Loan @8
fn main() -> Int {
    let xs = [1, 2, 3, 4];
    let r = array_ref(&xs, 0usize);
    let old = array_replace(&mut xs, 1usize, 5);
    *r +% old
}
