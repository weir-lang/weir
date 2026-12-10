// corpus.md §5.Q R-call-result-read-through-repointed ❌ R-Escape, R-Loan `fn deref1(q: &&Int) -> &Int { *q }`; `r = &x; y = deref1(q); r = &a;` with `q = &r`, `y` outliving `x`

// The callee reads through `q` as `r` is at the call, so `y` borrows `x`; a result carrying only `q`'s origins (`r`, and `a` where `q` was taken) reaches `x` only while `r` still points there, and the re-point hid it (hole, found by proof; decision 597). Borrow-liveness monitor.
//~ ERROR R-Escape @16
//~ ERROR R-Loan @16
//~ UNCHECKED violation borrow-liveness
fn deref1(q: &&Int) -> &Int { *q }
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
//| fn deref1(q: & &Int) -> &Int { *q }
//| let z = { let x = 7; r = &x; y = deref1(q); r = &a; 0 }; *y
