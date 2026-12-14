// corpus.md §5.S.4 A-loan-mut-generic-id-apart ✅ value 46: R-loan-mut-generic-id-handed's neighbour, `id<&mut Int>(&mut o.y)` beside `p = &o.x`: the call writes everything through the `&mut` it may hand back, which is `o.y` alone, so `p` lives (decision 13705)
// The footprint a handed-back operand takes covers the place it borrows, not its whole local. Rust accepts it.
//~ OUTCOME value 46
struct Pt: forget copy { x: Int, y: Int }
fn id<T>(x: T) -> T { x }
fn main() -> Int {
    let o = Pt { x: 41, y: 1 };
    let p = &o.x;
    let w = id<&mut Int>(&mut o.y);
    *w = 5;
    *p +% o.y
}
