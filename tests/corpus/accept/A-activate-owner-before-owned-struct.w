// corpus.md §5.O.3 A-activate-owner-before-owned-struct ✅ R-activate-owned-struct's neighbour: the tracked owner is activated while a local still owns it, then moved into the owned struct (value 1, trace `x`)
// Decision 6650: activation takes a local that is or borrows an owner; the struct that receives it afterwards is released through it by `destroy w`.
//~ OUTCOME value 1
//~ TRACE x
struct Node: forget copy { key: Int }
struct WT: destruct { r: Ref[home] Node, t: Tracked } drop { event("x") }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = alloc_ref(t, Node { key: 1 });
    let n = with t { r.key };
    let w = WT { r: r, t: t };
    destroy w;
    n
}
