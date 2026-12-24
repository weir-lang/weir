// corpus.md §5.V R-lock-ends-guard-repairs ❌ R-Escape: an `on_abort` guard outside the callback reads the borrow of the payload the callback kept, then overwrites it (decision 16240)
// An abort releases the lock as a return does, before any guard or `with` exit outside the callback runs (W-ClosureBorrow clause 9). KeepsAdversary's.
//~ ERROR R-Escape @13
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct Q: forget { f: &Int }
effect F { raise op y() -> !; }
handler HF for F { raise y() { 7 } }
fn see(n: Int) -> Unit { if n == 7 { event("old") } else { event("new") } }
fn main[lk: Lock]() -> Int {
    let z = 7; let t = mutex<Int>(4); let p = Q { f: &z };
    with h = HF {
        { lk.with_lock(&t, |y: &mut Int| -> Unit { p.f = &*y; h.y() }); }
        on_abort { lk.with_lock(&t, |y: &mut Int| -> Unit { *y = 5; }); see(*p.f); p.f = &z; };
        1
    }
}
