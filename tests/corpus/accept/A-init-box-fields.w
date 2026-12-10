// corpus.md §5.W.8 A-init-box-fields ✅ R-Init: a destruct struct initialised field by field
// Writing `s.a` into uninitialised storage overwrites nothing (no W-ExplicitDrop); once both fields are set, `s` is owned and destroyed whole.
//~ OUTCOME value 3
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc, f: Free]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    s.b = 2;
    let r = s.a.x +% s.b;
    destroy s;
    r
}
