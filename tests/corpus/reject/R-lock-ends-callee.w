// corpus.md §5.V R-lock-ends-callee ❌ R-Escape: a function's `with_lock` callback stores a borrow of a parameter's payload through its `&mut` parameter (decision 16240)
// The payload is lent for the call (W-ClosureBorrow clause 9): the next `with_lock` writes what the kept borrow lends. Judged in the function, whose caller sees no lock.
//~ ERROR R-Escape @6
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
fn touch[lk: Lock](q: &mut &Int, a: &Mutex[Int]) -> Unit { lk.with_lock(a, |y: &mut Int| -> Unit { *q = &*y; }) }
fn main[lk: Lock]() -> Int {
    let z = 7; let t = mutex<Int>(4); let p = &z;
    touch[lk](&mut p, &t);
    lk.with_lock(&t, |y: &mut Int| -> Unit { *y = 5; });
    *p
}
