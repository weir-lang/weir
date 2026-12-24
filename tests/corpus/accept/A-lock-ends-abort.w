// corpus.md §5.V A-lock-ends-abort ✅ R-lock-ends-abort's neighbours: a guard inside the callback repairs the holder before the abort leaves the lock; a borrow copied out, and one stored in, on a path that aborts, while what they borrow lives (decision 16240)
//~ OUTCOME value 13
// --- shared setup ---
struct Q: forget { f: &Int }
effect F { raise op y() -> !; }
handler HF for F { raise y() { 7 } }
fn repaired[lk: Lock]() -> Int { let z = 7; let t = mutex<Int>(4); let p = Q { f: &z };
    let r = with h = HF { lk.with_lock(&t, |y: &mut Int| -> Unit { { p.f = &*y; h.y() } on_abort { p.f = &z; }; }); 1 };
    lk.with_lock(&t, |y: &mut Int| -> Unit { *y = 5; }); *p.f }
fn copied[lk: Lock]() -> Int { let z = 7; let u = 4; let p = Q { f: &z }; let t = mutex<&Int>(&u);
    let r = with h = HF { lk.with_lock(&t, |y: &mut &Int| -> Unit { p.f = *y; h.y() }); 1 }; *p.f }
fn stored[lk: Lock]() -> Int { let z = 7; let w = 2; let t = mutex<&Int>(&z);
    let r = with h = HF { lk.with_lock(&t, |y: &mut &Int| -> Unit { *y = &w; h.y() }); 1 }; lk.with_lock(&t, |y: &mut &Int| -> Int { **y }) }
fn main[lk: Lock]() -> Int { repaired[lk]() +% copied[lk]() +% stored[lk]() }
