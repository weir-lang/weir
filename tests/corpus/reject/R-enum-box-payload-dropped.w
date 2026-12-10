// corpus.md §5.T R-enum-box-payload-dropped ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation region-liveness
struct N: forget { x: Int }
enum E: forget { A(Box[home] N), B(Int) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let e = with a { A(new[a.alloc] N { x: 1 }) };
    0
}
