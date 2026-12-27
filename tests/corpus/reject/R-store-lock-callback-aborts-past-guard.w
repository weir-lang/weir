// corpus.md §5.K.207 R-store-lock-callback-aborts-past-guard ❌ R-Escape: a lock's callback stores a borrow of `x` in `p` and aborts through a guard to a `with` around, after which `p` is read
// What the callback stored is there on the abort's way out of the lock and through the guard (decision 16626).
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
struct Q: forget { f: &Int }
effect F { raise op y() -> !; }
handler HF for F { raise y() { 7 } }
fn main[lk: Lock]() -> Int {
    let z = 7;
    let p = Q { f: &z };
    {
        let x = 1;
        let t = mutex<&Int>(&x);
        let a = with h = HF { { lk.with_lock(&t, |y: &mut &Int| -> Unit { p.f = *y; h.y() }); () } on_abort { () }; 1 };
    };
    *p.f
}
