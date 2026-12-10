// corpus.md §5.W.17 R-canon-resolve-doubling ❌ R-Canon: a `canon` step doubling its type (`Pair<Z, B>` to `W<Pair<Z, Pair<B, B>>>`) is stopped by the size it hands on, within a few steps, not by their count
// Decision 10830 (R-Canon clause 13): each declaration match spends the size of the `Self` it is matched at, so a type that doubles per step spends the budget within about a dozen steps; a limit counting steps or nesting alone would have built a type of 2^128 constructors first. Unchecked, the interpreter's resolution stops at the same limit.
//~ ERROR R-Canon @22
//~ UNCHECKED ill-formed
struct Z: forget {}
struct S<N>: forget {}
struct Pair<A, B>: forget {}
struct W<P>: forget {}
struct Done<B>: forget {}
effect Run<Self_, R> { tail op go(__self: &Self_) -> Int; }
effect Step<Self_, Q> { tail op go(__self: &Self_) -> Int; }
handler Run__W<P, Q, R> for Run<W<P>, R> { tail go(__self: &W<P>) { 0 } }
canon<P: canon(Step<Q>), Q: canon(Run<R>), R> Run<W<P>, R> = Run__W<P, Q, R>;
handler Run__Done<B> for Run<Done<B>, B> { tail go(__self: &Done<B>) { 0 } }
canon<B> Run<Done<B>, B> = Run__Done<B>;
handler Step__Z<B> for Step<Pair<Z, B>, W<Pair<Z, Pair<B, B>>>> { tail go(__self: &Pair<Z, B>) { 0 } }
canon<B> Step<Pair<Z, B>, W<Pair<Z, Pair<B, B>>>> = Step__Z<B>;
handler Step__S<A, B> for Step<Pair<S<A>, B>, W<Pair<A, S<B>>>> { tail go(__self: &Pair<S<A>, B>) { 0 } }
canon<A, B> Step<Pair<S<A>, B>, W<Pair<A, S<B>>>> = Step__S<A, B>;
fn main() -> Int {
    let x = W<Pair<Z, Z>> {};
    with h = canon Run<W<Pair<Z, Z>>, Z> { h.go(&x) }
}
