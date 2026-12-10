// corpus.md §5.J R-bound-carrier-lock-closure-within ❌ R-BoundSupply: a `within` block calls `with_lock` with a closure literal destroying the `D` its `&mut Option<D>` parameter, the mutex's payload, holds; `D`'s glue performs `Lg` through `l`, whose clause calls a row-less extern (decision 7155)
// The closure literal sees the payload only as its parameter; destroying it runs `D`'s glue with the capability in scope, `l`, from outside the block, held by its closed clause row `{foreign}` (R-BoundSupply clauses 1, 7; R-LockEnvelope). Unchecked, `effect-row` fires inside the block at the clause's extern call.
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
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
