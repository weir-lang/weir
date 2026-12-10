// corpus.md §5.T R-shape-ref-borrow-local ❌ R-ShapeStable, W-Type
// A borrow taken through a `Ref[r]` stays non-unique when bound to a local: its payload cannot be borrowed through it.
//~ ERROR W-Type @11
//~ ERROR R-ShapeStable @13
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    let o = &mut c.slot;
    match &mut *o {
        Full(p) => { c.slot = Empty; *p },
        Empty => 0,
    }
}
