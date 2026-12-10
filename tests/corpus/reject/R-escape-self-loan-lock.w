// corpus.md §5.S.2 R-escape-self-loan-lock ❌ R-Escape: `p.x.peer = &p.a` under `with_lock` leaves the mutex holding a loan of its own payload, then `destroy m` (decision 12634)
// What a locked callback stores into its payload the mutex holds, a borrow of the payload itself among it: `m` depends on itself as after `s.x.peer = &s.a` (R-Escape clause 4). The base dropped the payload's own nodes from what the mutex gained. Unchecked, borrow-liveness reports the read of the destroyed mutex's storage.
//~ ERROR R-Escape @16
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
