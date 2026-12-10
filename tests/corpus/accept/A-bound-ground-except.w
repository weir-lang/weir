// corpus.md §5.J A-bound-ground-except ✅ a function within `ground except {io}` allocates through the root `Alloc`
// `ground except {…}` is the complement over the seven ground atoms (effect-bounds.md §4.2): the root `Alloc`'s clause row `{heap, block, halt}` has no `io`, so it is admitted (R-BoundSupply).
//~ OUTCOME value 1
struct V: forget { x: Int }
fn mk[a: Alloc]() -> Int within ground except {io} { let v = new[a] V { x: 1 }; let x = v.x; forget v; x }
fn main[a: Alloc]() -> Int { mk[a]() }
