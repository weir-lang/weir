// corpus.md §5.D R-tracked-peer-bytes-store ❌ R-RegionRef: R-tracked-peer-borrow-store with a byte view of the younger peer's `Bytes[2]` field, `slice(&(*b).d, 0, 2)` (decision 12630)
// The reviewer's first witness (round r12553): a view names no region of the storage it borrows, and the base's check read only `get⟨t⟩`. Unchecked, object-liveness reports `bytes_len` of the destroyed `Bytes`.
//~ ERROR R-RegionRef @15
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: Bytes[2] } drop { event("leaf") }
struct Node: destruct { peer: &Bytes } drop {
    let p = self.peer;
    if 0usize < bytes_len(p) { event("bytes") } else { () }
}
fn main[al: Alloc]() -> Unit {
    let z: Bytes[2] = bytes_new(2usize);
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: slice(&z, 0usize, 2usize) });
    let b = alloc_ref(t, Leaf { d: bytes_new(2usize) });
    n.peer = slice(&(*b).d, 0usize, 2usize);
    destroy t
}
