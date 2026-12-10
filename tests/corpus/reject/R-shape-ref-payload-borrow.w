// corpus.md §5.T R-shape-ref-payload-borrow ❌ R-ShapeStable
//~ ERROR R-ShapeStable @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    match &c.slot {
        Full(p) => { c.slot = Empty; *p },
        Empty => 0,
    }
}
