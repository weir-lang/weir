// corpus.md §5.S.4 A-loan-mut-generic-boxed-by-value ✅ value 43: R-loan-mut-generic-store-boxed's neighbour, `keep<&mut Pt>(new Slot { v: &mut d }, &mut o)` beside `p = &o.x`: the box holds its `T` by value, not behind an `&mut`, so it is no store target, the `&mut o` writes nothing and `p` lives (decision 14536)
// The box dies in `keep`. Pins the by-value narrowing through a `Box`: read with its `T` holding borrows, `b` would count as storage for `x` and the call would end `p`'s loan. Rust refuses it (E0502); Weir ends a loan only where an access may meet the pair (decision 9394).
//~ OUTCOME value 43
struct Pt: forget copy { x: Int, y: Int }
struct Slot<T: forget>: forget { v: T }
fn keep<T: forget>[f: Free](b: Box[_] Slot<T>, x: T) -> Unit { forget x; destroy b }
fn main[al: Alloc, f: Free]() -> Int {
    let d = Pt { x: 0, y: 0 };
    let o = Pt { x: 41, y: 2 };
    let p = &o.x;
    keep<&mut Pt>[f](new[al] Slot<&mut Pt> { v: &mut d }, &mut o);
    *p +% o.y
}
