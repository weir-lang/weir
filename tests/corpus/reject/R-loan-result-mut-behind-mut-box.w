// corpus.md §5.S.2 R-loan-result-mut-behind-mut-box ❌ R-Loan: as R-loan-result-mut-behind-mut, the write through the result replacing the box a later shared borrow borrows into (decision 5377)
// `replace(p, …)` writes `x` through the result's loan, then a place of `m`'s storage alone, which the loan of `*x` did not meet: the old box is destroyed while `w` borrows its contents.
//~ ERROR R-Loan @11
//~ UNCHECKED violation object-liveness
fn get(r: &mut &mut Box[_] Int) -> &mut Box[_] Int { &mut **r }
fn main[a: Alloc, f: Free]() -> Int {
    let x = new[a] (1);
    let m = &mut x;
    let p = get(&mut m);
    let w = &*x;
    let old = replace(p, new[a] (5));
    destroy[f] old;
    let t = *w;
    destroy[f] x;
    t
}
