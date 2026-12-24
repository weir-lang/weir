// corpus.md §5.K.34 R-closure-repoint-mutex ❌ R-Loan: the `&mut` a captured mutex holds is re-pointed to `b` under its lock, and the closure writes through it under the lock while `s` borrows `b`
//~ ERROR R-Loan @11
// The callback runs on the payload with the loans the mutex holds (W-ClosureBorrow clause 8).
//~ UNCHECKED violation frozen-referent
fn ap(f: fn() -> Int) -> Int { f() }
fn main[lk: Lock]() -> Int {
    let a = 1; let b = 2;
    let c = mutex<&mut Int>(&mut a);
    let f = || -> Int {
        let s = &b;
        lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 5 }); *s };
    lk.with_lock(&c, |y: &mut &mut Int| -> Unit { *y = &mut b });
    ap(f)
}
