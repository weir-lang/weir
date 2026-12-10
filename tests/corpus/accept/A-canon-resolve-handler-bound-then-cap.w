// corpus.md §5.W.17 A-canon-resolve-handler-bound-then-cap ✅ R-Canon: a cycle `Run<W<Z>>` → handler bound `Run<V<Z>>` → capability `Run<W<Z>>` resolves from either root, the bound being installed only where a clause asks, so installation does not nest without end
// Decision 11643 (R-Canon clause 5): a requirement needed again does not resolve only where every link between nests the next in its installation; the verdict does not depend on which requirement is the root. Value 133.
//~ OUTCOME value 133
struct Z: forget {}
struct W<T>: forget {}
struct V<T>: forget {}
effect Run<Self_> { tail op go(n: Int) -> Int; }
handler HZ for Run<Z> { tail go(n: Int) { 0 } }
canon Run<Z> = HZ;
handler H1<A, B: canon(Run)> for Run<A> { tail go(n: Int) { if n == 0 { 100 } else { with h = canon Run<B> { h.go(n -% 1) +% 1 } } } }
canon<T: canon(Run)> Run<W<T>> = H1<W<T>, V<T>>;
handler H2<A, B>[e: Run<B>] for Run<A> { tail go(n: Int) { e.go(n) +% 10 } }
canon<T: canon(Run)> Run<V<T>> = H2<V<T>, W<T>>;
fn main() -> Int { with h = canon Run<W<Z>> { h.go(3) } }
