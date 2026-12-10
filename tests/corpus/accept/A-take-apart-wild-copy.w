// corpus.md §5.T A-take-apart-wild-copy ✅ W-Match clause 3: a `_` over a copy field binds nothing and owes nothing, so a struct is taken apart keeping only the fields it wants
// The `Int` `k` is dropped by `_`; the box is destroyed.
//~ OUTCOME value 9
struct P: forget { x: Int }
struct Entry: destruct { k: Int, b: Box[heap] P }
fn main[al: Alloc, f: Free]() -> Int {
    let e = Entry { k: 7, b: new[al] P { x: 9 } };
    match e { Entry(_, b) => { let x = (*b).x; destroy[f] b; x } }
}
//| let Entry { b, .. } = e;
