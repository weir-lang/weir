// corpus.md §5.L.4 A-store-lock-rc-of-ref-outlives ✅ value 5: a lock of an `Rc` cell holding a `Ref` to a mutex in an arena hands the callback `r: &mut Ref`, through which a nested lock stores `&z`, which outlives the arena and the cell
// The callback's parameter is no holder: its pointee holds a handle, no mutex in place (`lock_holders`), so the store lands in the arena's storage past the `Ref`, not in the `Rc` cell, which would refuse it (R-Store clauses 2, 3; decision 15315).
//~ OUTCOME value 5
// --- shared setup ---
struct Node: forget { peer: Option<&Int> }
fn main[al: Alloc, fr: Free, l1: Lock, l2: Lock]() -> Int {
    let z = 5;
    let t = arena[al]();
    let o = alloc_ref(t, mutex<Node>(Node { peer: None<&Int>() }));
    let rr = rc[al](mutex<Ref[t] Mutex[Node]>(o));
    l1.with_lock(&*rr, |r: &mut Ref[t] Mutex[Node]| -> Unit {
        l2.with_lock(&**r, |p: &mut Node| -> Unit {
            p.peer = Some<&Int>(&z);
        });
    });
    let v = l2.with_lock(&*o, |p: &mut Node| -> Int {
        match p.peer {
            Some(q) => *q,
            None => 0,
        }
    });
    destroy rr;
    destroy t;
    v
}
