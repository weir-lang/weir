// corpus.md §5.S.2 R-escape-self-loan-lock ❌ R-Escape: `p.x.peer = &p.a` under `with_lock` leaves the payload holding a borrow of itself past the lock, then `destroy m` (decisions 12634, 16240)
// The payload ends with the lock (W-ClosureBorrow clause 9), so the store is reported; decision 12634 had the mutex depend on itself and reported its `destroy`. Unchecked, borrow-liveness reports the read of the destroyed mutex's storage.
//~ ERROR R-Escape @15
//~ UNCHECKED violation borrow-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: Option<&Leaf> } drop {
    match self.peer {
        Some(l) => if l.d == 1u8 { event("one") } else { event("other") },
        None => (),
    }
}
struct S: destruct { a: Leaf, x: Node }
fn main[lk: Lock]() -> Unit {
    let m = mutex<S>(S { a: Leaf { d: 1u8 }, x: Node { peer: None<&Leaf>() } });
    lk.with_lock(&m, |p: &mut S| -> Unit { p.x.peer = Some<&Leaf>(&p.a); });
    destroy m
}
