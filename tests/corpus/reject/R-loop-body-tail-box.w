// corpus.md §5.O.1 R-loop-body-tail-box ❌ W-ExplicitDrop

// As R-loop-body-tail-linear with `loop { new[al] P { x: 1 } }` (§8.4). Explicit-drop monitor. A `loop` body's value is dropped every iteration: here a box, never destroyed (W-ExplicitDrop).
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    loop { new[al] P { x: 1 } }
}
