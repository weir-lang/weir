// corpus.md §5.W.8 R-init-partial-abort ❌ R-Init: an abort while a partly initialised local holds a box
// No guard can name `s` before it is complete, so the abort would leak `s.a`: R-Init at the throw; run unchecked, the box leaks.
//~ ERROR R-Init @10
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc, f: Free, t: Throw]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    if coin() { t.throw("m") } else { () };
    s.b = 2;
    destroy s;
    0
}
