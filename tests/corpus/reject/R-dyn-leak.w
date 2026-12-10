// corpus.md §5.W.18 R-dyn-leak ❌ W-ExplicitDrop

// A `dyn` box needs drop like a `Box` (its block is freed by the region's `Free`): one left owned at scope end is W-ExplicitDrop.
//~ UNCHECKED violation explicit-drop
//~ ERROR W-ExplicitDrop @7
fn main[al: Alloc]() -> Int {
    let f = dyn[al] |x: Int| -> Int { x };
    f(1)
}
