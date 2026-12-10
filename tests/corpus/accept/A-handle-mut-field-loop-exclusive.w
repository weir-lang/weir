// corpus.md §5.S.2 A-handle-mut-field-loop-exclusive ✅ value 5: R-handle-mut-field-loop-shared-write's neighbour, the same field loop over `y: &mut T`, `go<S>(&mut x)`, then `x.v` read
// `&mut y.[f]` through an `&mut` parameter reaches nothing shared (W-Type clause 15, fb60f3496).
//~ OUTCOME value 5
effect Poke<Self_> { tail op poke(p: &mut Self_) -> Unit; }
handler PokeI for Poke<Int> { tail poke(p: &mut Int) { *p = 5 } }
canon Poke<Int> = PokeI;
struct S: forget { v: Int }
fn go<T: reflect struct(Poke)>(y: &mut T) -> Unit {
    comptime for f in fields<T>() { with h = canon Poke<f> { h.poke(&mut y.[f]) }; };
}
fn main() -> Int { let x = S { v: 1 }; go<S>(&mut x); let s = &x.v; *s }
