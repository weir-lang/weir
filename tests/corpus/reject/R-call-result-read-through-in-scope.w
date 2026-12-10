// corpus.md §5.Q R-call-result-read-through-in-scope ❌ R-Loan `fn deref1(q: &&Int) -> &Int { *q }`; `r = &x; let w = deref1(q); r = &a; *w` inside `x`'s block

// Rejected since decision 644: `r = &x` writes `r` while `q = &r` is live, ending `q`'s loan: under freezing nothing re-points what a live `&` reaches (R-Loan, *Exclusivity*). Before: R-call-result-read-through-repointed's neighbour: the result borrows `x` and is read while `x` is live, after `r` was re-pointed (decision 597). Value 7.
//~ ERROR R-Loan @13
fn deref1(q: &&Int) -> &Int { *q }
fn main() -> Int {
    let a = 1;
    let r = &a;
    let q = &r;
    let z = {
        let x = 7;
        r = &x;
        let w = deref1(q);
        r = &a;
        *w
    };
    z
}
//| let z = { let x = 7; r = &x; let w = deref1(q); r = &a; *w };
