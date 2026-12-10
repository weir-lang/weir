// corpus.md §5.S.2 R-loan-result-behind-mut ❌ R-Loan: a call's result lends what the `&mut` its exclusive argument's referent holds points to, so a write through that `&mut` ends it (decision 5375)
// `peek(&mut m)` returns a borrow of `x`, the referent of the `&mut` in `m`. Its loan was a place in `m`'s storage at an unknown path, which the write to `*m`, a write of `x` through `m`'s own loan, did not meet. Run unchecked, `*w` reads the 5 written under a shared borrow, which frozen-referent observes, in Kernel W's semantics as in the interpreter (decision 6510). R-loan-result-behind-mut-box frees a box there instead.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn peek(r: &mut &mut Int) -> &Int { &**r }
fn main() -> Int {
    let x = 1;
    let m = &mut x;
    let w = peek(&mut m);
    *m = 5;
    *w
}
