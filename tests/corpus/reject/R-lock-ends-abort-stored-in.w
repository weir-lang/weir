// corpus.md §5.V R-lock-ends-abort-stored-in ❌ R-Escape: a callback stores a borrow into its payload and aborts, and what it borrows ends before the payload is read (decision 16240)
// An abort releases the lock as a return does, before any guard or `with` exit outside the callback runs (W-ClosureBorrow clause 9). The mutex holds what the body stored on that path too.
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
struct Q: forget { f: &Int }
effect F { raise op y() -> !; }
handler HF for F { raise y() { 7 } }
fn main[lk: Lock]() -> Int {
    let z = 7; let t = mutex<&Int>(&z);
    { let w = 1;
      let a = with h = HF { lk.with_lock(&t, |y: &mut &Int| -> Unit { *y = &w; h.y() }); 1 }; };
    lk.with_lock(&t, |y: &mut &Int| -> Int { **y })
}
