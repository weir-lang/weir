// corpus.md §5.V R-lock-ends-nested ❌ R-Escape: a callback stores a borrow of its payload into another mutex's payload (decision 16240)
// The payload is lent for the call (W-ClosureBorrow clause 9): the next `with_lock` writes what the kept borrow lends.
//~ ERROR R-Escape @8
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
fn main[lk: Lock, l2: Lock]() -> Int {
    let z = 7; let t = mutex<Int>(4); let p = mutex<&Int>(&z);
    lk.with_lock(&t, |y: &mut Int| -> Unit { l2.with_lock(&p, |w: &mut &Int| -> Unit { *w = &*y; }); });
    lk.with_lock(&t, |y: &mut Int| -> Unit { *y = 5; });
    let r9 = l2.with_lock(&p, |w: &mut &Int| -> Int { **w });  r9
}
