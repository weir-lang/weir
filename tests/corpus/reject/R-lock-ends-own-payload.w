// corpus.md §5.V R-lock-ends-own-payload ❌ R-Escape: a callback stores a borrow of one field of the payload into another field of it (decision 16240)
// The payload is lent for the call (W-ClosureBorrow clause 9): the next `with_lock` writes what the kept borrow lends.
//~ ERROR R-Escape @9
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct S: forget { a: Int, r: &Int }
fn main[lk: Lock]() -> Int {
    let z = 7; let t = mutex<S>(S { a: 4, r: &z });
    lk.with_lock(&t, |y: &mut S| -> Unit { (*y).r = &(*y).a; });
    lk.with_lock(&t, |y: &mut S| -> Unit { (*y).a = 5; });
    lk.with_lock(&t, |y: &mut S| -> Int { *(*y).r })
}
