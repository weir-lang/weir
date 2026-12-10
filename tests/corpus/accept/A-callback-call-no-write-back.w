// corpus.md §5.L.4 A-callback-call-no-write-back ✅ R-Store clause 4: a callback's call runs no write-back, since its code stores no borrow (W-ClosureBorrow clause 5), so handing it `&mut` of a parameter's referent beside a borrow of a local stores nothing there
// `f(p, &local)` made `*p` hold `local`, R-Store at `apply`'s exit (decision 1021; value 4).
//~ OUTCOME value 4
fn apply(p: &mut &Int, f: fn(&mut &Int, &Int) -> Int) -> Int {
    let local = 3;
    let n = f(p, &local);
    n +% **p
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    apply(&mut r, |p: &mut &Int, q: &Int| -> Int { *q *% **p })
}
