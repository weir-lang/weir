// corpus.md §5.V R-lock-ends-held-mut ❌ R-Escape: a callback keeps a borrow taken through the `&mut` its payload holds (decision 16240)
// The storage outlives the lock but the `&mut` stays in the payload, and the next lock writes through it: the loan taken through it ends with the lock.
//~ ERROR R-Escape @9
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct Q: forget { f: &Int }
fn main[lk: Lock]() -> Int {
    let z = 7; let x = 1; let t = mutex<&mut Int>(&mut x); let p = Q { f: &z };
    lk.with_lock(&t, |y: &mut &mut Int| -> Unit { p.f = &**y; });
    lk.with_lock(&t, |y: &mut &mut Int| -> Unit { **y = 5; });
    *p.f
}
