// corpus.md §5.Q R-call-declared-result-read-through-repointed ❌ R-Escape, R-Loan `fn deref1(q: &&Int) -> &{q} Int { *q }`: a declared origin `q` is what the argument reaches at the call

// As R-call-result-read-through-repointed, with the result declared to borrow from `q`: it borrows what the argument passed for `q` reaches at the call, `x` included (decision 597). Borrow-liveness monitor.
//~ ERROR R-Escape @16
//~ ERROR R-Loan @16
//~ UNCHECKED violation borrow-liveness
fn deref1(q: &&Int) -> &{q} Int { *q }
fn main() -> Int {
    let a = 1;
    let r = &a;
    let q = &r;
    let y = &a;
    let z = {
        let x = 7;
        r = &x;
        y = deref1(q);
        r = &a;
        0
    };
    *y
}
//| fn deref1(q: & &Int) -> &{q} Int { *q }
