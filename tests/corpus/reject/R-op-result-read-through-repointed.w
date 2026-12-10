// corpus.md §5.Q R-op-result-read-through-repointed ❌ R-Escape, R-Loan `tail peek(q: &&Int) { *q }`; `r = &x; y = h.peek(q); r = &a;` with `q = &r`, `y` outliving `x`

// As R-call-result-read-through-repointed, through an op: the clause reads through `q` as `r` is at the perform (decision 597). Borrow-liveness monitor.
//~ ERROR R-Escape @17
//~ ERROR R-Loan @17
//~ UNCHECKED violation borrow-liveness
effect P { tail op peek(q: &&Int) -> &Int; }
handler H for P { tail peek(q: &&Int) { *q } }
fn main() -> Int {
    let a = 1;
    let r = &a;
    let q = &r;
    let y = &a;
    let z = with h = H {
        let x = 7;
        r = &x;
        y = h.peek(q);
        r = &a;
        0
    };
    *y
}
//| effect P { tail fn peek(q: & &Int) -> &Int; }
//| handler H for P { tail fn peek(q: & &Int) { *q } }
