// corpus.md §5.K A-store-lock-rc-beside ✅ value 0: `w` holds a mutex in place and, beside it, an `Rc` cell of a mutex-free `Option<&Int>`; `with_lock` through `mx = &w.a` stores a borrow of `x`, which outlives `w`, in the in-place mutex's payload.
// A locking call lands in a holder's in-place `Lock` positions only, never in a handle's payload beside them (R-Store clause 14; decision 15466).

// --- shared setup ---
struct Two<A, B>: forget { a: A, b: B }
fn main[al: Alloc, Lock: Lock]() -> Int {
    let x = 5;
    let w = Two<Mutex[Option<&Int>], Rc[_] Option<&Int>> { a: mutex<Option<&Int>>(None<&Int>()), b: rc[al](None<&Int>()) };
    let mx = &w.a;
    Lock.with_lock(mx, |o: &mut Option<&Int>| -> Unit { let old = replace(o, Some<&Int>(&x)); destroy old; });
    destroy w;
    0
}
