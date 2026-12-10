// corpus.md §5.J A-bound-carrier-with-state-clause-quiet ✅ R-BoundSupply: R-bound-carrier-with-state-clause's neighbour: `l`'s handler runs nothing, so the block whose `with`'s clause destroys the state's `D` holds a clause row `{}` (decision 7153)
// The capability the `with` records has an empty closed clause row, within `soft`.
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
effect K { tail op go() -> Unit; }
handler KH[l: Lg](mut d: Option<D>) for K { tail go() { match replace(&mut self.d, None<D>()) { Some(x) => destroy x, None => () } } finally { let x = self.d; destroy x } }
limit soft = names only {Free, Lg, K} ground {heap, block};
fn main() -> Int {
    with l = LgF {
        within soft { with k = KH[l](Some<D>(D { n: 1 })) { k.go() } };
        1
    }
}
