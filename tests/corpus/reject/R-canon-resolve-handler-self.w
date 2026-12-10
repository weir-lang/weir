// corpus.md §5.W.17 R-canon-resolve-handler-self ❌ R-Canon: a canonical handler whose trait capability is the very requirement its declaration serves (`H<W<T>>` taking `Run<W<T>>`) resolves only through itself, so neither the declaration nor its use resolves; unchecked, the installation nests without end
// Decision 11641 (R-Canon clause 5): resolution opens what installing the declaration opens, its handler's trait capabilities with its bounds, so a capability needed again while it is being resolved does not resolve (decision 520). Before, resolution read the bounds only: `weir check` accepted, `weir run` ended inconclusive at the depth limit and `weir build` refused the nesting.
//~ ERROR R-Canon @12
//~ ERROR R-Canon @15
//~ UNCHECKED inconclusive depth
struct Z: forget {}
struct W<T>: forget {}
effect Run<Self_> { tail op go(__self: &Self_) -> Int; }
handler HZ for Run<Z> { tail go(__self: &Z) { 0 } }
canon Run<Z> = HZ;
handler H<A>[e: Run<A>] for Run<A> { tail go(__self: &A) { 1 } }
canon<T: canon(Run)> Run<W<T>> = H<W<T>>;
fn main() -> Int {
    let x = W<Z> {};
    with h = canon Run<W<Z>> { h.go(&x) }
}
