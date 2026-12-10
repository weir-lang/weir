// corpus.md §5.T R-take-apart-use-after ❌ W-Move: taking a struct apart consumes it, so reading it afterwards uses a moved value
// `e.k` after `match e { … }`; unchecked, the read finds the object gone.
//~ ERROR W-Move @9
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
struct Entry: destruct { k: Int, b: Box[heap] P }
fn main[al: Alloc, f: Free]() -> Int {
    let e = Entry { k: 7, b: new[al] P { x: 35 } };
    match e { Entry(k, b) => { destroy[f] b; k } } +% e.k
}
//| let Entry { k, b } = e; k +% e.k
