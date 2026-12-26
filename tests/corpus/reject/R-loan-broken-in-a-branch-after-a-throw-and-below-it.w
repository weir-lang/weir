// corpus.md §5.K.208 R-loan-broken-in-a-branch-after-a-throw-and-below-it ❌ R-Loan: `x18` is read after a write of `x16` in the branch, and again after the one below it, both past an operation that never answers
// Found by breaking the self-hosted check: with a mutant of `parts_trail` (origin.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @10
//~ ERROR R-Loan @12
//~ UNCHECKED outcome
fn main[rt0: Throw]() -> Int {
    let x16 = 6;
    let x18 = &x16;
    let x20 = rt0.throw("m19");
    if coin() { x16 = 3; let y21 = *x18; } else {};
    x16 = 6;
    let y27 = *x18;
    y27
}
