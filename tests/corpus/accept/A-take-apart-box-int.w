// corpus.md §5.T A-take-apart-box-int ✅ W-Match clause 3: a by-value `match` on a struct takes it apart, moving each field into its binder, so a non-copy field (a box) leaves an owned struct, which W-Move clause 3 refuses for `e.b`
// The arm owns the box `b` and the `Int` `k`, reads both and destroys the box; `e` is consumed by the `match`. 7 + 35.
//~ OUTCOME value 42
struct P: forget { x: Int }
struct Entry: destruct { k: Int, b: Box[heap] P }
fn main[al: Alloc, f: Free]() -> Int {
    let e = Entry { k: 7, b: new[al] P { x: 35 } };
    match e { Entry(k, b) => { let x = (*b).x; destroy[f] b; k +% x } }
}
//| let Entry { k, b } = e;
