// corpus.md §5.J R-bound-carrier-with-borrowed-finally ❌ R-BoundSupply: a handler holding `l: Lg`, whose state borrows an `Option<D>` from outside by `&mut`, is installed inside a `within` block, and its `finally` destroys the `D`; `D`'s glue performs `Lg` through `l`, whose clause calls a row-less extern (decision 7153)
// The `with` records by identity what the instance holds, here `l` from outside the block, and the `finally` runs the borrowed `D`'s glue through it inside the block, held by its closed clause row `{foreign}` (R-BoundSupply clauses 1, 5, 7). Unchecked, `effect-row` fires inside the block at the clause's extern call.
//~ ERROR R-BoundSupply @15
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
effect K { tail op go() -> Unit; }
handler KH[l: Lg](mut o: &mut Option<D>) for K { tail go() { () } finally { match replace(self.o, None<D>()) { Some(x) => destroy x, None => () } } }
limit soft = names only {Free, Lg, K} ground {heap, block};
fn main() -> Int {
    with l = LgF {
        let o = Some<D>(D { n: 1 });
        within soft { with k = KH[l](&mut o) { k.go() } };
        destroy o;
        1
    }
}
