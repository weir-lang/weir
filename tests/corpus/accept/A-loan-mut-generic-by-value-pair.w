// corpus.md §5.S.4 A-loan-mut-generic-by-value-pair ✅ value 42: R-loan-mut-generic-store-handed's neighbour, `both<&mut Pt>(&mut o, None)` with `both<T>(a: T, b: Option<T>) -> Bool`: an `Option<T>` passed by value holds no `&mut` of its own, so it is no store target, the `&mut o` writes nothing and `p = &o.x` lives (decision 14536)
// What a by-value parameter holds dies in the callee or leaves in its result, which names no `T` here. Pins the by-value narrowing: read with its `T` holding borrows, `b` would count as storage for `a` and the call would end `p`'s loan. Rust refuses it (E0502); Weir ends a loan only where an access may meet the pair (decision 9394).
//~ OUTCOME value 42
struct Pt: forget copy { x: Int, y: Int }
fn both<T: forget>(a: T, b: Option<T>) -> Bool {
    forget a;
    match b { Some(x) => { forget x; true }, None => false }
}
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    let s = both<&mut Pt>(&mut o, None<&mut Pt>);
    if s { 0 } else { *p +% 1 }
}
