// corpus.md §5.V R-lock-ends-box-payload ❌ R-Escape: a borrow into a `Box` payload is kept past the lock under which the box is replaced (decision 16240)
// The payload is lent for the call (W-ClosureBorrow clause 9): the next `with_lock` writes what the kept borrow lends.
//~ ERROR R-Escape @9
//~ UNCHECKED violation object-liveness
// --- shared setup ---
struct Q: forget { f: &Int }
fn main[lk: Lock, al: Alloc, fr: Free]() -> Int {
    let z = 7; let t = mutex<Box[_] Int>(new[al] (4)); let p = Q { f: &z };
    lk.with_lock(&t, |y: &mut Box[_] Int| -> Unit { p.f = &**y; });
    lk.with_lock(&t, |y: &mut Box[_] Int| -> Unit { let o = replace(y, new[al] (5)); destroy[fr] o; });
    let r9 = *p.f; destroy[fr] t; r9
}
