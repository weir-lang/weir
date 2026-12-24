// corpus.md §5.V R-lock-ends-abort ❌ R-Escape: a callback stores a borrow of its payload and aborts past the lock (decision 16240)
// The abort releases the lock as the return does, so the payload ends on that path too.
//~ ERROR R-Escape @11
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct Q: forget { f: &Int }
effect F { fallible op x() -> Int; }
handler HF for F { fallible x() { abort(7) } }
fn main[lk: Lock]() -> Int {
    let z = 7; let t = mutex<Int>(4); let p = Q { f: &z };
    let a = with h = HF { lk.with_lock(&t, |y: &mut Int| -> Unit { p.f = &*y; let v = h.x(); }); 0 };
    lk.with_lock(&t, |y: &mut Int| -> Unit { *y = 5; });
    *p.f
}
