// corpus.md §5.S.2 R-loan-result-behind-mut-box ❌ R-Loan: as R-loan-result-behind-mut, the write through `m` replacing the box the result borrows into (decision 5375)
// `replace(m, …)` writes `x` through `m`'s loan, which the result's loan, then a place of `m`'s storage alone, did not meet: the old box is destroyed while `w` borrows its contents.
//~ ERROR R-Loan @12
//~ UNCHECKED violation object-liveness
fn peek(r: &mut &mut Box[_] Int) -> &Int { &***r }
fn main[a: Alloc, f: Free]() -> Int {
    let x = new[a] (1);
    let m = &mut x;
    let w = peek(&mut m);
    let old = replace(m, new[a] (5));
    destroy[f] old;
    let t = *w;
    destroy[f] x;
    t
}
