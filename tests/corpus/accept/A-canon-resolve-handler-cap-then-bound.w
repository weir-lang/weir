// corpus.md §5.W.17 A-canon-resolve-handler-cap-then-bound ✅ R-Canon: a declaration whose handler's capability `Run<V<T>>` comes back to its own requirement `Run<W<T>>` through another handler's parameter bound resolves at the declaration and at its use, the cycle crossing a bound a clause installs only where it asks
// Decision 11643 (R-Canon clause 5): the declaration's handler resolves its capabilities under its own requirement, and a requirement needed again across a handler's parameter's bound is met, as recursion. Value 223.
//~ OUTCOME value 223
struct Z: forget {}
struct W<T>: forget {}
struct V<T>: forget {}
effect Run<Self_> { tail op go(n: Int) -> Int; }
handler HZ for Run<Z> { tail go(n: Int) { 0 } }
canon Run<Z> = HZ;
handler H1<A, B>[e: Run<B>] for Run<A> { tail go(n: Int) { if n == 0 { 100 } else { e.go(n -% 1) +% 1 } } }
canon<T: canon(Run)> Run<W<T>> = H1<W<T>, V<T>>;
handler H2<A, B: canon(Run)> for Run<A> { tail go(n: Int) { if n == 0 { 200 } else { with h = canon Run<B> { h.go(n -% 1) +% 10 } } } }
canon<T: canon(Run)> Run<V<T>> = H2<V<T>, W<T>>;
fn main() -> Int { with h = canon Run<W<Z>> { h.go(5) } }
