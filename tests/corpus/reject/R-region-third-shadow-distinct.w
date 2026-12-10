// corpus.md §5.K.17 R-region-third-shadow-distinct ❌ W-Type

// Three arenas named `s`: the second's box is not the third's type (W-Type). Each shadowing binder gets a new per-check identity (`s#2`, `s#3`). (decision 126 mutation pass; kills `fresh_region_id`'s `+=` → `*=`)
//~ ERROR W-Type @11
struct N: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let s = arena[al]();
    let b = with s { new[s.alloc] N { x: 1 } };
    let s = arena[al]();
    let c: Box[s] N = b;
    let m = c.x;
    destroy c;
    m
}
//~ UNCHECKED violation region-identity
