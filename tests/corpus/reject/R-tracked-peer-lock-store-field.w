// corpus.md §5.D R-tracked-peer-lock-store-field ❌ R-RegionRef: R-tracked-peer-lock-store with the mutex a field of a tracked `H`, locked through `mx = &(*o).m` (decision 12634)
// The `&Mutex` borrows storage past `o`'s handle, in `t`, whatever field it names (R-RegionRef clause 3). Unchecked, object-liveness reports the read.
//~ ERROR R-RegionRef @18
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: Option<&Leaf> } drop {
    match self.peer {
        Some(l) => if l.d == 1u8 { event("one") } else { event("other") },
        None => (),
    }
}
struct H: destruct { m: Mutex[Node] }
fn main[al: Alloc, lk: Lock]() -> Unit {
    let t = tracked_arena[al]();
    let o = alloc_ref(t, H { m: mutex<Node>(Node { peer: None<&Leaf>() }) });
    let b = alloc_ref(t, Leaf { d: 1u8 });
    let mx = &(*o).m;
    lk.with_lock(mx, |p: &mut Node| -> Unit { p.peer = Some<&Leaf>(&*b); });
    destroy t
}
