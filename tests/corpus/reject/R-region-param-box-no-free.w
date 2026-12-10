// corpus.md §5.D.1 R-region-param-box-no-free ❌ R-DropRow
// Destroying `Box[r] P` inside `fn drop_box<r: region>(b: Box[r] P)` requires `free⟨r⟩` in `Δ`; without `Free[r]`, `destroy b` is rejected (R-DropRow; ambient monitor).
//~ ERROR R-DropRow @6
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
fn drop_box<r: region>(b: Box[r] P) -> Int { let v = b.x; destroy b; v }
fn main[al: Alloc]() -> Int {
    let b = new[al] P { x: 4 };
    drop_box(b)
}
