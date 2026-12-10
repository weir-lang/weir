// corpus.md §5.W.17 R-canon-resolve-diverge ❌ R-Canon: `canon` declarations whose bounds hand each step a larger `Self` (`Pair<Z, B>` steps to `W<Pair<Z, S<B>>>`) never end resolving `Run<W<Pair<Z, Z>>, Z>`, which stops at the limit
// Decision 10830 (R-Canon clause 13): since decision 4065 a bound may sit on a parameter another bound's result fixes, so the declarations are a rewrite system run at resolution. This one never repeats a requirement, so the inductive cut of decision 520 never fires: `weir check` ran past 120 s with growing memory. Resolution now spends one budget per use and reports at the installation, naming the first and last bounds it followed. Unchecked, the interpreter's resolution stops at the same limit.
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
handler Step__Z<B> for Step<Pair<Z, B>, W<Pair<Z, S<B>>>> { tail go(__self: &Pair<Z, B>) { 0 } }
canon<B> Step<Pair<Z, B>, W<Pair<Z, S<B>>>> = Step__Z<B>;
handler Step__S<A, B> for Step<Pair<S<A>, B>, W<Pair<A, S<B>>>> { tail go(__self: &Pair<S<A>, B>) { 0 } }
canon<A, B> Step<Pair<S<A>, B>, W<Pair<A, S<B>>>> = Step__S<A, B>;
fn main() -> Int {
    let x = W<Pair<Z, Z>> {};
    with h = canon Run<W<Pair<Z, Z>>, Z> { h.go(&x) }
}
