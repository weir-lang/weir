// corpus.md §5.W.17 A-canon-resolve-limit-shared ✅ R-Canon: `canon Depth<Pair<S^125<Z>, S^9<Z>>>` resolves within the budget: its second chain's requirements were resolved within its first, and one resolution spends for each requirement once (137 and 8001 of 8192)
// Decision 11643 (R-Canon clause 13): a requirement resolved meeting no repeat resolves again where the same use needs it, without spending; the same two chains over distinct constructors spend 8193 and are refused (R-canon-resolve-limit-over). Before, this program was that case. Value 2.
//~ OUTCOME value 2
struct Z: forget {}
struct S<N>: forget {}
struct Pair<A, B>: forget {}
effect Depth<Self_> { tail op go(__self: &Self_) -> Int; }
handler DZ for Depth<Z> { tail go(__self: &Z) { 0 } }
canon Depth<Z> = DZ;
handler DS<N> for Depth<S<N>> { tail go(__self: &S<N>) { 1 } }
canon<N: canon(Depth)> Depth<S<N>> = DS<N>;
handler DP<A, B> for Depth<Pair<A, B>> { tail go(__self: &Pair<A, B>) { 2 } }
canon<A: canon(Depth), B: canon(Depth)> Depth<Pair<A, B>> = DP<A, B>;
fn main() -> Int {
    let x = Pair<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>, S<S<S<S<S<S<S<S<S<Z>>>>>>>>>> {};
    with h = canon Depth<Pair<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>, S<S<S<S<S<S<S<S<S<Z>>>>>>>>>>> { h.go(&x) }
}
