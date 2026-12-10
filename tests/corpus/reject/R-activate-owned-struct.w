// corpus.md §5.O.3 R-activate-owned-struct ❌ W-Name `with w { … }` of an owned struct, whose tracked owner field owns its home: the struct binds that region but is no owner (ill-formed run)
// R-Home clause 15 makes a homed struct with an owner field a binder of its home, so `owner_region` named the struct's region and `with w { … }` was accepted; only a value that is or borrows an owner is activated (R-Owner clause 3, W-Name clause 3), and the run ended ill-formed (`w` is not a region owner). Decision 6650 (hole, found by mutation: `just mutate-set`, mutant 39191 of A-owner-self-field-read-before-release).
//~ ERROR W-Name @11
//~ UNCHECKED ill-formed
struct Node: forget copy { key: Int }
struct WT: destruct { r: Ref[home] Node, t: Tracked } drop { event("x") }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = alloc_ref(t, Node { key: 1 });
    let w = WT { r: r, t: t };
    let n = with w { r.key };
    destroy w;
    n
}
