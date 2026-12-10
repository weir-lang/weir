// corpus.md §5.W.8 R-init-field-twice ❌ W-ExplicitDrop: a field of uninitialised storage written twice
// The first write initialises `s.a`; the second overwrites the box it holds, which leaks (mutation fuzzer, decision 427). Run unchecked, the box is still owned at scope exit.
//~ ERROR W-ExplicitDrop @17
//~ UNCHECKED violation explicit-drop
struct P: forget {
    x: Int,
}

struct S: destruct {
    a: Box[heap] P,
    b: Int,
}

fn main[al: Alloc, f: Free]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    s.a = new[al] P { x: 1 };
    s.b = 2;
    let r = s.a.x;
    destroy s;
    r
}
