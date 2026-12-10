// corpus.md §5.J A-bound-carrier-lock-closure-within-quiet ✅ R-BoundSupply: R-bound-carrier-lock-closure-within's neighbour: `l`'s handler runs nothing, so the block whose `with_lock` closure destroys the payload's `D` holds a clause row `{}` (decision 7155)
// The capability the payload's glue runs has an empty closed clause row, within `soft`.
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
limit soft = names only {Free, Lg, Lock} ground {heap, block};
fn main[lk: Lock]() -> Int {
    with l = LgF {
        let m = mutex<Option<D>>(Some<D>(D { n: 1 }));
        within soft { lk.with_lock(&m, |x: &mut Option<D>| -> Unit { match replace(x, None<D>()) { Some(y) => destroy y, None => () } }) };
        destroy m;
        1
    }
}
