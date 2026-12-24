// corpus.md §5.V R-lock-ends-abort-copied-out ❌ R-Escape: a callback copies out a borrow its payload holds and aborts, and what it borrows ends before the copy's use (decision 16240)
// An abort releases the lock as a return does, before any guard or `with` exit outside the callback runs (W-ClosureBorrow clause 9). The copy borrows what the payload does on that path too.
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
struct Q: forget { f: &Int }
effect F { raise op y() -> !; }
handler HF for F { raise y() { 7 } }
fn main[lk: Lock]() -> Int {
    let z = 7; let p = Q { f: &z };
    { let x = 1; let t = mutex<&Int>(&x);
      let a = with h = HF { lk.with_lock(&t, |y: &mut &Int| -> Unit { p.f = *y; h.y() }); 1 }; };
    *p.f
}
