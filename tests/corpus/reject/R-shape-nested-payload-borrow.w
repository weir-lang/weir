// corpus.md §5.T R-shape-nested-payload-borrow ❌ R-ShapeStable
//~ ERROR R-ShapeStable @12
//~ ERROR R-ShapeStable @13
//~ UNCHECKED violation shape
enum Inner: forget copy { Val(Int), Empty }
enum Outer: forget copy { Wrap(Inner), Nothing }
struct Boxed: forget copy { out: Outer }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Boxed { out: Wrap(Val(9)) });
    match &r.out {
        Wrap(inner) => match &(*inner) {
            Val(p) => { r.out = Wrap(Empty); *p },
            Empty => 0,
        },
        Nothing => 0,
    }
}
