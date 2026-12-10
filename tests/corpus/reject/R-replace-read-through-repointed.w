// corpus.md §5.Q R-replace-read-through-repointed ❌ R-Escape, R-Loan `let pp = &mut r; let x = 7; r = &x; y = replace(pp, &b); r = &a;` in a block `y` outlives

// `replace` returns what `pp` points to at the call, `&x`: its result carries what its arguments reach there, not only `pp`'s origins (decision 597). Borrow-liveness monitor.
//~ ERROR R-Escape @16
//~ ERROR R-Loan @16
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let a = 1;
    let b = 2;
    let y = &a;
    let r = &a;
    let z = {
        let pp = &mut r;
        let x = 7;
        r = &x;
        y = replace(pp, &b);
        r = &a;
        0
    };
    *y
}
//| let z = { let pp = &mut r; let x = 7; r = &x; y = replace(pp, &b); r = &a; 0 }; *y
