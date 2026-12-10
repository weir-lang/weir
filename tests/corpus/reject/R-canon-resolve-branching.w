// corpus.md §5.W.17 R-canon-resolve-branching ❌ R-Canon: a `canon` declaration with two bounds that each resolve `Run` again opens a binary tree of requirements, which the budget bounds by their total, not their depth
// Decision 10830 (R-Canon clause 13): one budget covers every requirement a use opens, so a tree of requirements, two per step and each larger, ends after as many constructors matched as a chain does, however wide it grows.
//~ ERROR R-Canon @18
struct Z: forget {}
struct S<N>: forget {}
struct Pair<A, B>: forget {}
struct W<P, P2>: forget {}
effect Run<Self_> { tail op go(__self: &Self_) -> Int; }
effect Step<Self_, Q> { tail op go(__self: &Self_) -> Int; }
handler Run__W<P, Q, P2, Q2> for Run<W<P, P2>> { tail go(__self: &W<P, P2>) { 0 } }
canon<P: canon(Step<Q>), Q: canon(Run), P2: canon(Step<Q2>), Q2: canon(Run)> Run<W<P, P2>> = Run__W<P, Q, P2, Q2>;
handler Step__Z<B> for Step<Pair<Z, B>, W<Pair<Z, S<B>>, Pair<S<Z>, B>>> { tail go(__self: &Pair<Z, B>) { 0 } }
canon<B> Step<Pair<Z, B>, W<Pair<Z, S<B>>, Pair<S<Z>, B>>> = Step__Z<B>;
handler Step__S<A, B> for Step<Pair<S<A>, B>, W<Pair<A, S<B>>, Pair<Z, S<B>>>> { tail go(__self: &Pair<S<A>, B>) { 0 } }
canon<A, B> Step<Pair<S<A>, B>, W<Pair<A, S<B>>, Pair<Z, S<B>>>> = Step__S<A, B>;
fn main() -> Int {
    let x = W<Pair<Z, Z>, Pair<Z, Z>> {};
    with h = canon Run<W<Pair<Z, Z>, Pair<Z, Z>>> { h.go(&x) }
}
