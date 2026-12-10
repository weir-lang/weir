// corpus.md §5.D R-tracked-peer-option-store ❌ R-RegionRef: R-tracked-peer-borrow-store with `Option<&Leaf>`, the node made holding `None` (decision 12630)
// Unchecked, object-liveness reports the read through the payload.
//~ ERROR R-RegionRef @16
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: Option<&Leaf> } drop {
    match self.peer {
        Some(l) => if l.d == 1u8 { event("one") } else { event("other") },
        None => (),
    }
}
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: None<&Leaf>() });
    let b = alloc_ref(t, Leaf { d: 1u8 });
    n.peer = Some<&Leaf>(&*b);
    destroy t
}
