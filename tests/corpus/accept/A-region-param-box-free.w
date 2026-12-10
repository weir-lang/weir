// corpus.md §5.D.1 A-region-param-box-free ✅ R-DropRow
// `drop_box<r: region>[f: Free[r]](b: Box[r] P)` reclaims `b` through `f: Free[r]` without an owner parameter in scope (value 11).
//~ OUTCOME value 11
struct P: forget { x: Int }
fn drop_box<r: region>[f: Free[r]](b: Box[r] P) -> Int {
    let v = b.x;
    destroy b;
    v
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 11 } };
    drop_box[a.free](b)
}
