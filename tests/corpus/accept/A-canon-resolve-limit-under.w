// corpus.md §5.W.17 A-canon-resolve-limit-under ✅ R-Canon: `canon Depth<Pair<S^105<Z>, T^67<Y>>>` resolves structurally through `canon<A: canon(Depth), B: canon(Depth)> Depth<Pair<A, B>>`, spending exactly the whole budget of 8192
// Decisions 10830, 11643 (R-Canon clause 13): resolving `Depth<S^k<Z>>` matches a `Self` of k + 1 constructors and opens `Depth<S^(k-1)<Z>>`, so a chain of k spends (k + 1)(k + 2) / 2, and here 175 for the `Pair`, 5671 and 2346: 8192. The two chains share no requirement, which a resolution spends for once. R-canon-resolve-limit-over spends one more. A chain alone resolves 126 deep (8128) and not 127 (8256). Value 2.
//~ OUTCOME value 2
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
    let x = Pair<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>, T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<Y>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>> {};
    with h = canon Depth<Pair<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>, T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<T<Y>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>> { h.go(&x) }
}
