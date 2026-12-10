// corpus.md §5.W.17 R-canon-terminates-second-op ❌ R-Canon: a canonical handler's second `terminates` clause installs its own trait and performs that op on its own argument, not a part of it (decision 3815)
// R-canon-terminates-recursive with the recursion in the clause of the trait's second op: clause 9's edge goes to that clause, `narrow`'s own node, so it lies on a cycle that is neither structural nor descending (`__self` is the argument itself, not a strict part) and the handler serves no trait with a `terminates` op (R-Canon clauses 6 and 9, through clause 3). Both ops are `terminates`, so the installation's row carries no `diverge` and only clause 9 sees the recursion. No monitor watches divergence: the unchecked run recurses until the interpreter's depth limit.
//~ UNCHECKED inconclusive depth
//~ ERROR R-Canon @14
effect Show<Self_> {
    tail op wide(__self: &Self_) -> Int terminates;
    tail op narrow(__self: &Self_) -> Int terminates;
}
struct K: forget copy { k: Int }
handler ShowK for Show<K> {
    tail wide(__self: &K) { 0 }
    tail narrow(__self: &K) { with h = canon Show<K> { h.narrow(__self) } }
}
canon Show<K> = ShowK;
fn main() -> Int {
    let x = K { k: 1 };
    with h = canon Show<K> { h.narrow(&x) }
}
