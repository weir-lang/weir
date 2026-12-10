// corpus.md §5.S.2 R-handle-mut-field-loop-shared-write ❌ W-Type: a field loop of `go<T: reflect struct(Poke)>(y: &T)` hands `&mut y.[f]` to a writer, through the shared borrow `y`; `main` reads `x.v` through `s` after (HuntK HOLE-1, r02)
// A field-loop place is judged by W-Type clause 15 as the place it names (fb60f3496): `&mut y.[f]` dereferences the `&T` `y`, a shared borrow, so it is W-Type. Before, the field loop's place escaped the judgement and the program was accepted. Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-field-loop-exclusive.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
effect Poke<Self_> { tail op poke(p: &mut Self_) -> Unit; }
handler PokeI for Poke<Int> { tail poke(p: &mut Int) { *p = 5 } }
canon Poke<Int> = PokeI;
struct S: forget { v: Int }
fn go<T: reflect struct(Poke)>(y: &T) -> Unit {
    comptime for f in fields<T>() { with h = canon Poke<f> { h.poke(&mut y.[f]) }; };
}
fn main() -> Int { let x = S { v: 1 }; let y = &x; let s = &x.v; go<S>(y); *s }
