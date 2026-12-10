// corpus.md §5.Q R-call-result-read-through-repointed-back ❌ R-Loan `fn deref1(q: &&Int) -> &Int { *q }`; `r = &x; r = &a; y = deref1(q);` with `q = &r`, `y` outliving `x`

// Rejected since decision 644: `r = &x` writes `r` while `q = &r` is live, ending `q`'s loan: under freezing nothing re-points what a live `&` reaches (R-Loan, *Exclusivity*). Before: R-call-result-read-through-repointed's neighbour: `r` points back at `a` before the call, so the result borrows only what `q` reaches there, not every borrow `r` once held (decision 597). Value 1.
//~ ERROR R-Loan @15
fn deref1(q: &&Int) -> &Int { *q }
fn main() -> Int {
    let a = 1;
    let r = &a;
    let q = &r;
    let y = &a;
    let z = {
        let x = 7;
        r = &x;
        r = &a;
        y = deref1(q);
        0
    };
    *y
}
//| let z = { let x = 7; r = &x; r = &a; y = deref1(q); 0 }; *y
