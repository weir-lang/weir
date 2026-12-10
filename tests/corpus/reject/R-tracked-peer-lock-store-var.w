// corpus.md §5.D R-tracked-peer-lock-store-var ❌ R-RegionRef: R-tracked-peer-lock-store with the lock taken through `mx = &*o`, a borrow of the mutex held in a local (decision 12634)
// The payload lies where the handle `mx` borrows through points, in `t` (R-RegionRef clause 3). Unchecked, object-liveness reports the read.
//~ ERROR R-RegionRef @17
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
    let mx = &*o;
    lk.with_lock(mx, |p: &mut Node| -> Unit { p.peer = Some<&Leaf>(&*b); });
    destroy t
}
