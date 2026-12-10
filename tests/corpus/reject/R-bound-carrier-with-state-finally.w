// corpus.md §5.J R-bound-carrier-with-state-finally ❌ R-BoundSupply: a handler holding `l: Lg`, whose state holds a `D` its `finally` destroys, is installed inside a `within` block; `D`'s glue performs `Lg` through `l`, whose clause calls a row-less extern (decision 7153)
// Handlers installed inside the block are its body's, and their `with` records by identity what the instance holds: here `l`, from outside the block, which the `finally` runs there through the state's glue, held by its closed clause row `{foreign}` (R-BoundSupply clauses 1, 5, 7). Unchecked, `effect-row` fires inside the block at the clause's extern call.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
effect K { tail op go() -> Unit; }
handler KH[l: Lg](d: D) for K { tail go() { () } finally { let x = self.d; destroy x } }
limit soft = names only {Free, Lg, K} ground {heap, block};
fn main() -> Int {
    with l = LgF {
        within soft { with k = KH[l](D { n: 1 }) { k.go() } };
        1
    }
}
//| effect Lg {
//|     fn lg(n: Int);
//| }
//|
//| extern "C" fn poke(a: Int) -> Int {
//|     a
//| }
//|
//| handler LgF: shared for Lg {
//|     fn lg(n: Int) {
//|         poke(n);
//|     }
//| }
//|
//| struct D: destruct {
//|     n: Int,
//| } drop with Lg {
//|     Lg.lg(self.n)
//| }
//|
//| effect K {
//|     fn go();
//| }
//|
//| handler KH(d: D) for K with Lg {
//|     fn go() {}
//|     finally {
//|         let x = self.d;
//|         destroy x
//|     }
//| }
//|
//| limit soft = names only {Free, Lg, K} ground {heap, block};
//|
//| fn main() -> Int {
//|     with l = LgF {
//|         within soft { with k = KH(D { n: 1 }) { k.go() } }
//|         1
//|     }
//| }
