// corpus.md §5.K.208 R-loan-kept-after-a-throw-and-a-branch ❌ R-Loan: `x18` is read after `x16` was assigned; what follows an operation that never answers is judged as any code is
// Found by breaking the self-hosted check: with a mutant of `fork` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @11
//~ UNCHECKED outcome
fn main[rt0: Throw]() -> Int {
    let x16 = 6;
    let x18 = &x16;
    let x20 = rt0.throw("m19");
    if coin() {} else {};
    x16 = 6;
    let y27 = *x18;
    y27
}
