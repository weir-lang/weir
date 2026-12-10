// corpus.md §5.Q R-closure-result-read-through-repointed ❌ R-Escape, R-Loan `let f = |p: &&Int| -> &Int { *p }`; `r = &x; y = f(q); r = &a;`

// As R-call-result-read-through-repointed, through a closure call (decision 597). Borrow-liveness monitor.
//~ ERROR R-Escape @16
//~ ERROR R-Loan @16
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let a = 1;
    let r = &a;
    let q = &r;
    let y = &a;
    let f = |p: &&Int| -> &Int { *p };
    let z = {
        let x = 7;
        r = &x;
        y = f(q);
        r = &a;
        0
    };
    *y
}
//| let f = |p: & &Int| -> &Int { *p };
//| let z = { let x = 7; r = &x; y = f(q); r = &a; 0 }; *y
