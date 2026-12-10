// corpus.md §5.L.16 R-project-temporary-box ❌ W-ExplicitDrop

// Projecting `v` out of a fresh box drops the box, so its storage is never reclaimed by `free` (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct P: forget { v: Int }
fn main[alloc: Alloc]() -> Int {
    (new[alloc] P { v: 1 }).v
}
//| (new[alloc] P { v: 1 }).v   // P: forget
