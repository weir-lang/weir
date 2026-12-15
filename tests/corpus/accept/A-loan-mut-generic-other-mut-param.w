// corpus.md §5.S.4 A-loan-mut-generic-other-mut-param ✅ value 42: R-loan-mut-generic-store-handed's neighbour, `two<&mut Pt>(&mut o, &mut n)` beside `p = &o.x`, `two<A>(a: A, v: &mut Int)`: the other parameter's type names no type parameter, so it cannot store the `A`, the callee hands nothing back, the `&mut o` writes nothing and `p` lives (decision 14530)
// `two` forgets `a` and writes `1` through `v`. Pins that only a parameter whose type names one of `a`'s type parameters counts as a store target: counted by any `&mut` alone, `v` would end `p`'s loan. Rust refuses it (E0502); Weir ends a loan only where an access may meet the pair (decision 9394).
//~ OUTCOME value 42
struct Pt: forget copy { x: Int, y: Int }
fn two<A: forget>(a: A, v: &mut Int) -> Unit { forget a; *v = 1 }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let n = 0;
    let p = &o.x;
    two<&mut Pt>(&mut o, &mut n);
    *p +% n
}
