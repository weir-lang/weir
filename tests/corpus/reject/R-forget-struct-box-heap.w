// corpus.md §5.O.3 R-forget-struct-box-heap ❌ W-ExplicitDrop

// As R-forget-struct-box-dropped, with the box in `main`'s heap (`new[al]`), which is never released: the interpreter's end-of-run sweep (a heap box neither destroyed nor leaked at an outcome other than `Halt`) observes it. Explicit-drop monitor. The heap is never released: the end-of-run sweep finds the box the implicit drop of `w` abandoned.
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let w = W { b: new[al] P { x: 1 } };
    1
}
