// corpus.md §5.L.4 A-owner-self-field-read-before-release ✅ R-owner-self-field-read-after-release's neighbour: the glue reads `self.r` before releasing the owner field
// Decision 2946. The read checks `t`, which is still live, so the node is read before the tracked arena's release runs its destructor (value 0).
//~ OUTCOME value 0
struct Node: forget copy { key: Int }
struct WT: destruct { r: Ref[home] Node, t: Tracked } drop { let k = (*self.r).key; let t = self.t; destroy t; event("x") }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = alloc_ref(t, Node { key: 1 });
    let w = WT { r: r, t: t };
    destroy w;
    0
}
