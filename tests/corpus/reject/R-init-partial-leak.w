// corpus.md §5.W.8 R-init-partial-leak ❌ R-Init: a partly initialised local holding a box ends
// `s.a` holds a box but `s` is never complete, so it can never be destroyed whole: R-Init at its scope end; run unchecked, the box leaks.
//~ ERROR R-Init @11
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    0
}
