// corpus.md §5.T R-shape-ref-mut-payload-borrow ❌ R-ShapeStable, W-Type
//~ ERROR W-Type @10
//~ ERROR R-ShapeStable @11
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    match &mut c.slot {
        Full(p) => { c.slot = Empty; *p },
        Empty => 0,
    }
}
