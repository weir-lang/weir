// corpus.md §5.Q R-call-store-read-through-repointed ❌ R-Escape, R-Loan `fn put(o: &mut &Int, q: &&Int) -> Unit { *o = *q; () }`; `r = &x; put(&mut y, q); r = &a;`

// What a callee stores through an `&mut` argument is read through the others as they are at the call: `y` gains what `q` reaches there, `x` included (R-Store clause 4; decision 597). Borrow-liveness monitor.
//~ ERROR R-Escape @16
//~ ERROR R-Loan @16
//~ UNCHECKED violation borrow-liveness
fn put(o: &mut &Int, q: &&Int) -> Unit { *o = *q; () }
fn main() -> Int {
    let a = 1;
    let r = &a;
    let q = &r;
    let y = &a;
    let z = {
        let x = 7;
        r = &x;
        put(&mut y, q);
        r = &a;
        0
    };
    *y
}
//| fn put(o: &mut &Int, q: & &Int) -> Unit { *o = *q; () }
//| let z = { let x = 7; r = &x; put(&mut y, q); r = &a; 0 }; *y
