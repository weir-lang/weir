// corpus.md §5.D R-tracked-peer-lock-store ❌ R-RegionRef: R-tracked-peer-borrow-store with the store made under `with_lock` into a tracked `Mutex<Node>`'s payload (decision 12634)
// A locked callback's store into its payload lands in the mutex's storage, here past `o`'s handle in `t`: it is a store into a value already in `t`, judged as the assignment through the handle is (R-RegionRef clause 3). Unchecked, object-liveness reports the read.
//~ ERROR R-RegionRef @16
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: Option<&Leaf> } drop {
    match self.peer {
        Some(l) => if l.d == 1u8 { event("one") } else { event("other") },
        None => (),
    }
}
fn main[al: Alloc, lk: Lock]() -> Unit {
    let t = tracked_arena[al]();
    let o = alloc_ref(t, mutex<Node>(Node { peer: None<&Leaf>() }));
    let b = alloc_ref(t, Leaf { d: 1u8 });
    lk.with_lock(&*o, |p: &mut Node| -> Unit { p.peer = Some<&Leaf>(&*b); });
    destroy t
}
