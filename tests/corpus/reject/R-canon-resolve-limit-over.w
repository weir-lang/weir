// corpus.md §5.W.17 R-canon-resolve-limit-over ❌ R-Canon: `canon Depth<Pair<S^125<Z>, T^9<Y>>>` would spend 8193 of the 8192 budget (137, 8001 and 55), so it does not resolve, as Rust refuses a requirement past its recursion limit
// Decisions 10830, 11643 (R-Canon clause 13): A-canon-resolve-limit-under spends exactly the budget; this one more, its chains sharing no requirement (with `S^9<Z>` in place of `T^9<Y>` the second chain is resolved within the first and spends nothing). The requirements shrink and would end, but the limit is a fixed constant, never a termination proof, so the verdict reads the program alone. Unchecked, each installation resolves one level and the run ends.
//~ ERROR R-Canon @22
struct Z: forget {}
struct S<N>: forget {}
struct Y: forget {}
struct T<N>: forget {}
struct Pair<A, B>: forget {}
effect Depth<Self_> { tail op go(__self: &Self_) -> Int; }
handler DZ for Depth<Z> { tail go(__self: &Z) { 0 } }
canon Depth<Z> = DZ;
handler DS<N> for Depth<S<N>> { tail go(__self: &S<N>) { 1 } }
canon<N: canon(Depth)> Depth<S<N>> = DS<N>;
handler DY for Depth<Y> { tail go(__self: &Y) { 0 } }
canon Depth<Y> = DY;
handler DT<N> for Depth<T<N>> { tail go(__self: &T<N>) { 1 } }
canon<N: canon(Depth)> Depth<T<N>> = DT<N>;
handler DP<A, B> for Depth<Pair<A, B>> { tail go(__self: &Pair<A, B>) { 2 } }
canon<A: canon(Depth), B: canon(Depth)> Depth<Pair<A, B>> = DP<A, B>;
fn main() -> Int {
    let x = Pair<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>, T<T<T<T<T<T<T<T<T<Y>>>>>>>>>> {};
    with h = canon Depth<Pair<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>, T<T<T<T<T<T<T<T<T<Y>>>>>>>>>>> { h.go(&x) }
}
