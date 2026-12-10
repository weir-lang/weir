// corpus.md §5.T R-arena-enum-box ❌ R-RegionRef
//~ ERROR R-RegionRef @8
//~ UNCHECKED violation region-liveness
struct N: forget { x: Int }
enum E: forget { A(Box[home] N), B(Int) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = with a { alloc_ref(a, A(new[a.alloc] N { x: 1 })) };
    0
}
