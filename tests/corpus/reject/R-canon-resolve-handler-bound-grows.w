// corpus.md §5.W.17 R-canon-resolve-handler-bound-grows ❌ R-Canon: a canonical handler whose parameter's `canon` bound is at a type larger than its declaration's `Self` (`Y: canon(Run)` at `S<S<N>>` for `Run<S<N>>`) needs ever larger types, so the budget refuses the declaration and its use
// Decision 11643 (R-Canon clauses 5, 13): resolution opens the handler's parameters' `canon` bounds, so `Run<S<Z>>` needs `Run<S<S<Z>>>`; its declaration's bound `Run<S<Z>>` is met, a handler's bound lying between, and each turn opens a larger one until the budget is spent. Before, `weir check` accepted it after 100 s. Unchecked, no clause asks for the bound: value 1.
//~ ERROR R-Canon @11
//~ ERROR R-Canon @14
struct Z: forget {}
struct S<N>: forget {}
effect Run<Self_> { tail op go(__self: &Self_) -> Int; }
handler HZ for Run<Z> { tail go(__self: &Z) { 0 } }
canon Run<Z> = HZ;
handler H<X, Y: canon(Run)> for Run<S<X>> { tail go(__self: &S<X>) { 1 } }
canon<N: canon(Run)> Run<S<N>> = H<N, S<S<N>>>;
fn main() -> Int {
    let x = S<Z> {};
    with h = canon Run<S<Z>> { h.go(&x) }
}
