// corpus.md §5.S.2 R-handle-mut-field-loop-variant-view ❌ W-Type, R-Loan: a variant view `[v](p)` of `match &*x` hands `&mut p.[f]` to a writer of the `&mut n` the variant holds; `main` reads through `s` after (HuntK HOLE-1, r09)
// The view's binder `p` is reached through the shared borrow `&*x`, so `&mut p.[f]` is W-Type (clause 15, fb60f3496). `p` also holds the view's shared loan `&*x` (decision 11010), which the call writing through its argument ends: the field loop's back edge carries that to the next field's `&mut p.[f]`, R-Loan. Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-field-loop-exclusive.
//~ ERROR W-Type @11
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Poke<Self_> { tail op poke(p: &mut Self_) -> Unit; }
handler PokeM for Poke<&mut Int> { tail poke(p: &mut &mut Int) { **p = 5 } }
canon Poke<&mut Int> = PokeM;
enum E2: forget { A(&mut Int), B }
fn go<T: reflect(Poke)>(x: &T) -> Unit {
    comptime match &*x { [v](p) => { comptime for f in v.fields() { with h = canon Poke<f> { h.poke(&mut p.[f]) }; }; () } }
}
fn main() -> Int { let n = 0; let z = 0; let x = A(&mut n); let s = match &x { A(r) => &**r, B => &z }; go<E2>(&x); *s }
