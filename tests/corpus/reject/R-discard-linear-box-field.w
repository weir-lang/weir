// corpus.md §5.O.3 R-discard-linear-box-field ❌ R-Linear

// As R-discard-linear-destruct-field with `L { b: Box[home] P }`. Explicit-drop monitor. `discard` runs nothing: the box field's `free⟨r⟩` would never run (R-Linear).
//~ ERROR R-Linear @10
//~ UNCHECKED violation explicit-drop
struct P: forget { v: Int }
struct L: linear { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let l = L { b: new[al] P { v: 1 } };
    discard l;
    1
}
