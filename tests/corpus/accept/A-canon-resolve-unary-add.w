// corpus.md §5.W.17 A-canon-resolve-unary-add ✅ R-Canon: `canon` declarations computing unary addition (`Run<W<Pair<a, b>>, c>` resolves exactly when c = a + b) resolve 20 + 20 within the budget, in milliseconds
// Decision 10830 (R-Canon clause 13): each `Step` moves one `S` from `a` to `b` and `Run` runs the result, a rewrite system that ends. Resolution keeps what it found per `Self` (`Index::self_args`), so the chain is walked once: 20 + 20 spends 3694, and spikes/canon-termination/add-800.w, which took 62 s, is refused by the limit in about a second. Value 0.
//~ OUTCOME value 0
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
handler Step__Z<B> for Step<Pair<Z, B>, Done<B>> { tail go(__self: &Pair<Z, B>) { 0 } }
canon<B> Step<Pair<Z, B>, Done<B>> = Step__Z<B>;
handler Step__S<A, B> for Step<Pair<S<A>, B>, W<Pair<A, S<B>>>> { tail go(__self: &Pair<S<A>, B>) { 0 } }
canon<A, B> Step<Pair<S<A>, B>, W<Pair<A, S<B>>>> = Step__S<A, B>;
fn main() -> Int {
    let x = W<Pair<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>, S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>> {};
    with h = canon Run<W<Pair<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>, S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>>, S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>> { h.go(&x) }
}
