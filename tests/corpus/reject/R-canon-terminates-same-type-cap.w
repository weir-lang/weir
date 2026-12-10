// corpus.md §5.W.17 R-canon-terminates-same-type-cap ❌ R-Canon: a canonical handler takes its own trait as a trait capability at the very type it serves (decision 3815)
// `Rev<A>` serves `Less<A>` and takes `L: Less<A>`, which resolution supplies with `Rev<A>` again (R-Canon clause 5). That trait-capability edge runs at `A`, the type served, not strictly inside it (not structural), and hands `less` `other`, not a strict part of `*__self` (not descending), so `Rev` lies on a cycle that ends by neither and its trait has a `terminates` op (R-Canon clauses 6 and 9, through clause 3 at the `canon`). Nothing installs it: the unchecked run returns 0.
//~ ERROR R-Canon @10
effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}
handler Rev<A>[L: Less<A>] for Less<A> {
    tail less(__self: &A, other: &A) { L.less(other, __self) }
}
canon<A: canon(Less)> Less<A> = Rev<A>;
fn main() -> Int {
    0
}
