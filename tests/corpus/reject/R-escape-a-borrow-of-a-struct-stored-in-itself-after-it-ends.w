// corpus.md §5.K.208 R-escape-a-borrow-of-a-struct-stored-in-itself-after-it-ends ❌ R-Escape, W-Move: `s` is destroyed, then a borrow of its field `a` is stored in its field `b` through `r`; it is destroyed again after it
// Found by breaking the self-hosted check: with a mutant of `lands` (nodes.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Escape @13
//~ ERROR W-Move @14
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
struct S: destruct { a: Int, b: &Int, h: Box[home] P }
fn main[al: Alloc]() -> Int {
    let z = 0;
    let s: S = S { a: 1, b: &z, h: new[al] P { x: 1 } };
    let r = &mut s;
    destroy s;
    (*r).b = &(*r).a;
    destroy s;
    0
}
