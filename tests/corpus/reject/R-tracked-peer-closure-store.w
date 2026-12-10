// corpus.md §5.D R-tracked-peer-closure-store ❌ R-RegionRef: R-tracked-peer-borrow-store with the store made by a closure that captures both handles (decision 12630)
// A closure may store what lies outside it into a captured owner's region (W-ClosureBorrow); the store is R-RegionRef clause 3's wherever it runs. Unchecked, object-liveness reports the read.
//~ ERROR R-RegionRef @14
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &Leaf } drop {
    if self.peer.d == 1u8 { event("one") } else { event("other") }
}
fn main[al: Alloc]() -> Unit {
    let z = Leaf { d: 7u8 };
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: &z });
    let b = alloc_ref(t, Leaf { d: 1u8 });
    let f = || -> Unit { n.peer = &*b; };
    f();
    destroy t;
    destroy z
}
