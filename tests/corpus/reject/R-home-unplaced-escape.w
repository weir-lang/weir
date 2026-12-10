// corpus.md §5.K.5 R-home-unplaced-escape ❌ R-Escape

// The unplaced literal has type `L[s]`, which cannot leave the block owning `s` (region-liveness monitor). An unplaced `L` takes its home from `to`: `L[s]` cannot leave the block that owns `s`.
//~ ERROR R-Escape @9
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct L: forget { to: Ref[home] P }
fn main[al: Alloc]() -> Int {
    let l = { let s = arena[al](); let p = alloc_ref(s, P { x: 5 }); L { to: p } };
    l.to.x
}
//| let l = { let s = arena(); let p = alloc_ref(s, P { x: 5 }); L { to: p } }; l.to.x
