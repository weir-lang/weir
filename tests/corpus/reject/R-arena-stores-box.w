// corpus.md §5.O.3 R-arena-stores-box ❌ R-RegionRef

// An arena runs no destructors and frees no box at release, so its `alloc_ref` requires `must_destroy(T) = false`, not only `needs_drop(T) = false`: a `Box` of a `forget` type is no longer stored, never freed (§8.1). Region-liveness monitor.
//~ ERROR R-RegionRef @9
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = with a { alloc_ref(a, new[a.alloc] P { x: 1 }) };
    r.x
}
//| struct P: forget { x: Int }
//| fn main() -> Int {
//|     let a = arena();
//|     let r = with a { alloc_ref(a, new[a.alloc] P { x: 1 }) };
//|     r.x
//| }
