// corpus.md §5.V R-lock-ends-capture-field ❌ R-Escape: a `with_lock` callback stores a borrow of the payload in a captured struct's field, read after another lock wrote the payload (decision 16240)
// The payload is lent for the call (W-ClosureBorrow clause 9): the next `with_lock` writes what the kept borrow lends.
//~ ERROR R-Escape @9
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct Q: forget { f: &Int }
fn main[lk: Lock]() -> Int {
    let z = 7; let t = mutex<Int>(4); let p = Q { f: &z };
    lk.with_lock(&t, |y: &mut Int| -> Unit { p.f = &*y; });
    lk.with_lock(&t, |y: &mut Int| -> Unit { *y = 5; });
    let r9 = *p.f;  r9
}
