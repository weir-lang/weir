// corpus.md §5.V R-lock-ends-loop-abort ❌ R-Escape: in a loop, a callback keeps a borrow taken through the `&mut` its payload holds and aborts past the lock and the loop (decision 16240)
// A loop's second pass takes the loan again under the id of its first, older than the callback's stand-ins: it ends with the lock by what it lends, not by its age (W-ClosureBorrow clause 9). KeepsAdversary's round9, `mut.fld.for.raise`.
//~ ERROR R-Escape @13
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct T: forget { x: Int }
struct Q: forget { f: &Int }
effect F { raise op y() -> !; }
handler HF for F { raise y() { 7 } }
fn main[lk: Lock]() -> Int {
    let z = 7; let u = T { x: 4 }; let t = mutex<&mut T>(&mut u); let p = Q { f: &z };
    let r = with h = HF { for i in 0..2 {
        lk.with_lock(&t, |y: &mut &mut T| -> Unit { p.f = &(**y).x; h.y(); });
    }; 1 };
    lk.with_lock(&t, |y: &mut &mut T| -> Unit { (**y).x = 5; });
    *p.f
}
