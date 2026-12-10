// corpus.md §5.W.17 R-canon-resolve-handler-cap-unbounded ❌ R-Canon: a canonical handler whose trait capability is at a type larger than its declaration's `Self`, the declaration with no bound to repeat, resolves at ever larger types until the budget is spent, at the declaration and at its use
// Decision 11643 (R-Canon clauses 5, 13): resolution opens the handler's trait capability `Run<S<S<N>>>` for `Run<S<N>>`, which never repeats a requirement, so the budget stops it, naming the capability it followed. Before, `weir check` accepted it after 99 s. Unchecked, each installation nests the next until the depth limit.
//~ ERROR R-Canon @12
//~ ERROR R-Canon @15
//~ UNCHECKED inconclusive depth
struct Z: forget {}
struct S<N>: forget {}
effect Run<Self_> { tail op go(__self: &Self_) -> Int; }
handler HZ for Run<Z> { tail go(__self: &Z) { 0 } }
canon Run<Z> = HZ;
handler H<X, Y>[e: Run<Y>] for Run<S<X>> { tail go(__self: &S<X>) { 1 } }
canon<N> Run<S<N>> = H<N, S<S<N>>>;
fn main() -> Int {
    let x = S<Z> {};
    with h = canon Run<S<Z>> { h.go(&x) }
}
