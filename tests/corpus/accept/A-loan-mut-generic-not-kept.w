// corpus.md §5.S.4 A-loan-mut-generic-not-kept ✅ value 44: R-loan-mut-generic-id-handed's neighbour, `second<A, B>(&mut o, 3)` returns its `B` only: nothing it may hand back names `A`, so the `&mut o` it is given writes nothing and `p = &o.x` lives (decision 13705)
// Whether a callee may hand back a parameter is read from its signature: the result's declared type, or a parameter it may store through, naming that parameter's type parameter. Rust refuses it (E0502); Weir ends a loan only where an access may meet the pair (decision 9394).
//~ OUTCOME value 44
struct Pt: forget copy { x: Int, y: Int }
fn second<A: forget, B>(a: A, b: B) -> B { forget a; b }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    let n = second<&mut Pt, Int>(&mut o, 3);
    *p +% n
}
