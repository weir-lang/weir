// corpus.md §5.L.16 R-project-temporary-borrow ❌ W-Type

// A field reached through a returned borrow, or borrowed out of a temporary, is not a place: bind the value first.
//~ ERROR W-Type @11
//~ ERROR W-Type @12
//~ UNCHECKED ill-formed
struct P: forget { v: Int }
fn id(x: &P) -> &P { x }
fn main() -> Int {
    let p = P { v: 1 };
    let r = &(P { v: 2 }).v;
    id(&p).v +% *r
}
//| let r = &(P { v: 2 }).v;
//| id(&p).v + *r
