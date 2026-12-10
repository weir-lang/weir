// corpus.md §5.T R-enum-box-variant-dropped ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
struct N: forget { x: Int }
enum E: forget { A(Box[home] N), B(Int) }
fn main[a: Alloc]() -> Int {
    let e = A(new[a] N { x: 1 });
    0
}
