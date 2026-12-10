// corpus.md §5.W.17 R-canon-glue-foreign-expansive ❌ R-Canon, W-Type: R-canon-glue-foreign-resolved's refusal stands in a program that also holds an unrelated expansive use, which W-Type refuses besides
// Decision 11644 (W-Type clause 13 × R-Canon clause 5): with an expansive use in the program, the walk over what an installation reaches visits each declaration once, at its first instance, and still reports what that instance's clauses do, here the drop glue of `G` running `foreign` outside the trait row. Unchecked, `effect-row` fires where the glue's extern call runs inside the canonical clause.
//~ ERROR R-Canon @13
//~ ERROR W-Type @16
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
struct Grow<T>: forget {}
fn grow<T>() -> Int { grow<Grow<T>>() }
