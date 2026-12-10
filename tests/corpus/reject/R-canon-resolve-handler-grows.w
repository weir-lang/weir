// corpus.md §5.W.17 R-canon-resolve-handler-grows ❌ R-Canon: a canonical handler whose trait capability is at a type larger than its declaration's `Self` (`Run<S<S<N>>>` installed for `Run<S<N>>`) resolves only through its declaration's bound at the smaller type, so neither the declaration nor its use resolves
// Decisions 11641, 11643 (R-Canon clause 5): resolution opens the handler's trait capabilities beside the declaration's bounds, so `Run<S<Z>>` needs `Run<S<S<Z>>>`, whose declaration's bound needs `Run<S<Z>>` while it is being resolved (decision 520). Before, `weir check` accepted it after 49 s. Unchecked, each installation nests the next until the depth limit.
//~ ERROR R-Canon @12
//~ ERROR R-Canon @15
//~ UNCHECKED inconclusive depth
struct Z: forget {}
struct S<N>: forget {}
effect Run<Self_> { tail op go(__self: &Self_) -> Int; }
handler HZ for Run<Z> { tail go(__self: &Z) { 0 } }
canon Run<Z> = HZ;
handler H<X, Y>[e: Run<Y>] for Run<S<X>> { tail go(__self: &S<X>) { 1 } }
canon<N: canon(Run)> Run<S<N>> = H<N, S<S<N>>>;
fn main() -> Int {
    let x = S<Z> {};
    with h = canon Run<S<Z>> { h.go(&x) }
}
