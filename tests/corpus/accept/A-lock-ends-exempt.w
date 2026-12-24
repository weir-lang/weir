// corpus.md §5.V A-lock-ends-exempt ✅ R-lock-ends-capture-field's neighbours: a borrow the payload holds is copied out, or reborrowed where it is shared; a borrow of the payload stored and overwritten under the lock (decision 16240)
//~ OUTCOME value 9
// --- shared setup ---
struct Q: forget { f: &Int }
fn copied[lk: Lock]() -> Int { let z = 7; let x = 1; let t = mutex<&Int>(&x); let p = Q { f: &z };
    lk.with_lock(&t, |y: &mut &Int| -> Unit { p.f = *y; }); lk.with_lock(&t, |y: &mut &Int| -> Unit { *y = &z; }); *p.f }
fn reborrowed[lk: Lock]() -> Int { let z = 7; let x = 1; let t = mutex<&Int>(&x); let p = Q { f: &z };
    lk.with_lock(&t, |y: &mut &Int| -> Unit { p.f = &**y; }); lk.with_lock(&t, |y: &mut &Int| -> Unit { *y = &z; }); *p.f }
fn overwritten[lk: Lock]() -> Int { let z = 7; let t = mutex<Int>(4); let p = Q { f: &z };
    lk.with_lock(&t, |y: &mut Int| -> Unit { p.f = &*y; let v = *p.f; p.f = &z; }); lk.with_lock(&t, |y: &mut Int| -> Unit { *y = 5; }); *p.f }
fn main[lk: Lock]() -> Int { copied[lk]() +% reborrowed[lk]() +% overwritten[lk]() }
