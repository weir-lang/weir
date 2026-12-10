// corpus.md §5.D.1 A-region-param-free ✅ R-DropRow
// `kill<r: region>[f: Free[r]](b: Box[r] N)` reclaims `b` through `f: Free[r]` for both an arena region and `heap` (value 3).
//~ OUTCOME value 3
struct N: forget { x: Int }
fn kill<r: region>[f: Free[r]](b: Box[r] N) -> Int {
    let v = b.x;
    destroy b;
    v
}
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let b1 = with a { new[a.alloc] N { x: 1 } };
    let b2 = new[al] N { x: 2 };
    kill[a.free](b1) +% kill[fr](b2)
}
