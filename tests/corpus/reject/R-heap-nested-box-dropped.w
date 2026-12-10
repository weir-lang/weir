// corpus.md §5.D.1 R-heap-nested-box-dropped ❌ W-ExplicitDrop
// In a helper `make[a: Alloc[heap]]()`, a `forget` struct holding `Box[home] P` placed in `heap` is still `must_destroy` and cannot be dropped implicitly at scope end; unchecked, `heap_sweep` catches the abandoned heap box (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
fn make[a: Alloc[heap]]() -> Int {
    let w = W { b: new[a] P { x: 1 } };
    1
}
fn main[al: Alloc]() -> Int { make[al]() }
