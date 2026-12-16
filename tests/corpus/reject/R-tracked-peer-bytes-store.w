// corpus.md §5.D R-tracked-peer-bytes-store ❌ R-RegionRef: R-tracked-peer-borrow-store with a byte view of the younger peer's `Array[2] u8` field, `slice(array_view(&(*b).d), 0, 2)` (decision 12630)
// The reviewer's first witness (round r12553): a view names no region of the storage it borrows, and the base's check read only `get⟨t⟩`. Unchecked, object-liveness reports `bytes_len` of the destroyed byte array.
//~ ERROR R-RegionRef @15
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: Array[2] u8 } drop { event("leaf") }
struct Node: destruct { peer: &Slice u8 } drop {
    let p = self.peer;
    if 0usize < bytes_len(p) { event("bytes") } else { () }
}
fn main[al: Alloc]() -> Unit {
    let z: Array[2] u8 = array_repeat(0u8, 2usize);
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: slice(array_view(&z), 0usize, 2usize) });
    let b = alloc_ref(t, Leaf { d: array_repeat(0u8, 2usize) });
    n.peer = slice(array_view(&(*b).d), 0usize, 2usize);
    destroy t
}
