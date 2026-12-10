// corpus.md §5.W.17 A-canon-resolve-handler-cap-diamond ✅ R-Canon: a handler capability `Run<P<N, N>>` opening `Run<N>` twice beside the declaration's own bound `Run<N>` resolves seven levels deep, each requirement resolved once within the budget
// Decision 11643 (R-Canon clauses 5, 13): one resolution keeps the requirements it resolved meeting no repeat, so a diamond spends once per level, not three times. Value 128.
//~ OUTCOME value 128
struct Z: forget {}
struct S<N>: forget {}
struct P<A, B>: forget {}
effect Run<Self_> { tail op go(n: Int) -> Int; }
handler HZ for Run<Z> { tail go(n: Int) { 1 } }
canon Run<Z> = HZ;
handler HP<A, B>[a: Run<A>, b: Run<B>] for Run<P<A, B>> { tail go(n: Int) { a.go(n) +% b.go(n) } }
canon<A: canon(Run), B: canon(Run)> Run<P<A, B>> = HP<A, B>;
handler HS<X, Y>[e: Run<Y>] for Run<S<X>> { tail go(n: Int) { e.go(n) } }
canon<N: canon(Run)> Run<S<N>> = HS<N, P<N, N>>;
fn main() -> Int { with h = canon Run<S<S<S<S<S<S<S<Z>>>>>>>> { h.go(1) } }
