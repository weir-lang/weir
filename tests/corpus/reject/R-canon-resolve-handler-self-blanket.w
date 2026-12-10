// corpus.md §5.W.17 R-canon-resolve-handler-self-blanket ❌ R-Canon: a blanket `canon<X: canon(Other)> Run<X>` whose handler takes `Run<X>` again resolves only through itself, though its bound is of another trait at the same type, so neither the declaration nor its use resolves
// Decision 11641 (R-Canon clause 5): resolution skips a handler's trait capability only where it repeats a bound's requirement, trait and arguments both, so the capability `Run<X>` beside the bound `Other<X>` is resolved, and needed again while it is resolved does not resolve.
//~ ERROR R-Canon @12
//~ ERROR R-Canon @15
//~ UNCHECKED inconclusive depth
struct Z: forget {}
effect Other<Self_> { tail op go(__self: &Self_) -> Int; }
handler HO for Other<Z> { tail go(__self: &Z) { 0 } }
canon Other<Z> = HO;
effect Run<Self_> { tail op go(__self: &Self_) -> Int; }
handler H<A>[e: Run<A>] for Run<A> { tail go(__self: &A) { 1 } }
canon<X: canon(Other)> Run<X> = H<X>;
fn main() -> Int {
    let x = Z {};
    with h = canon Run<Z> { h.go(&x) }
}
