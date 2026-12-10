// corpus.md §5.J R-bound-carrier-with-state-clause ❌ R-BoundSupply: a handler holding `l: Lg`, whose clause destroys the `D` its state holds, is installed and performed inside a `within` block; `D`'s glue performs `Lg` through `l`, whose clause calls a row-less extern (decision 7153)
// The `with` records by identity what the instance holds, here `l` from outside the block; the block performs `go`, whose clause runs the state's glue through `l`, held by its closed clause row `{foreign}` (R-BoundSupply clauses 1, 5, 7), though `soft` admits the atom `Lg`. Unchecked, `effect-row` fires inside the block at the clause's extern call.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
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
