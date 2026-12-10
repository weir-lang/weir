// corpus.md §5.T R-take-apart-wild-box ❌ W-ExplicitDrop: a `_` over a struct field that must be destroyed drops it, and `_` destroys nothing (W-ExplicitDrop clause 4), as for a variant's payload
// The box in `b` would leak.
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct P: forget { x: Int }
struct Entry: destruct { k: Int, b: Box[heap] P }
fn main[al: Alloc]() -> Int {
    let e = Entry { k: 7, b: new[al] P { x: 35 } };
    match e { Entry(k, _) => k }
}
