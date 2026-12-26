// corpus.md §5.K.208 R-region-tracked-peer-borrowed-from-an-arena-of-the-same-name ❌ W-ExplicitDrop: `n`'s callback reads `peer`, which the first `t` lists and the second does not: two arenas of one name are no peers (R-RegionRef), and each is owed its `destroy`
// Found by breaking the self-hosted check: with a mutant of `keep_stored` (gets.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @9
//~ ERROR W-ExplicitDrop @11
//~ UNCHECKED violation explicit-drop
struct Leaf: destruct { name: Str }
struct CbNode: destruct { on_drop: fn() -> Unit }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let peer = alloc_ref(t, Leaf { name: "x" });
    let t = tracked_arena[al]();
    let n = alloc_ref(t, CbNode { on_drop: || -> Unit { event(peer.name) } });
}
