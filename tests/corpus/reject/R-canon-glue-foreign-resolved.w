// corpus.md §5.W.17 R-canon-glue-foreign-resolved ❌ R-Canon: a generic canonical clause destroys its `T`, resolved at a struct whose drop glue calls an extern with no declared row (decision 7294)
// The glue the clause runs at the resolved instance is its own code: `foreign` is in no trait row (R-Canon clause 7), as for an extern the clause calls directly (R-canon-foreign-direct). Unchecked, `effect-row` fires where the glue's extern call runs inside the canonical clause.
//~ ERROR R-Canon @12
//~ UNCHECKED violation effect-row
extern "C" fn poke_c(a: Int) -> Int { a }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct G: destruct { n: Int } drop { let z = poke_c(self.n); }
struct W<U>: destruct { u: U }
canon<U> Consume<W<U>> = DropIt<W<U>>;
fn main[fr: Free]() -> Unit {
    with h = canon Consume<W<G>>[fr] { h.consume(W<G> { u: G { n: 1 } }) }
}
