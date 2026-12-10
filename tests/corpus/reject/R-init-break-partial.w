// corpus.md §5.W.8 R-init-break-partial ❌ R-Init: a `break` leaves a partly initialised local holding a box
// The `break` ends `s`'s scope as a block end does, so its exit state must carry what is uninitialised (Flow::fork, check_exit_path); run unchecked, the box leaks (decision 457; hole, found by review).
//~ ERROR R-Init @11
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc]() -> Int {
    loop {
        let s: S = uninit;
        s.a = new[al] P { x: 1 };
        break;
    };
    0
}
