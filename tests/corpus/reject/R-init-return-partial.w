// corpus.md §5.W.8 R-init-return-partial ❌ R-Init: a `return` leaves a partly initialised local holding a box
// As R-init-partial-leak, but the scope ends at a `return`, whose exit state carries what is uninitialised (Flow::fork); run unchecked, the box leaks (decision 457; hole, found by review).
//~ ERROR R-Init @10
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    return 0;
}
