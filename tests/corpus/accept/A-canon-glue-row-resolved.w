// corpus.md §5.W.17 A-canon-glue-row-resolved ✅ R-Canon: R-canon-glue-foreign-resolved with the glue's extern declaring the row `{ Free }`, an effect of the trait row (decision 7294)
// What the glue runs with no capability is the extern's declared atom `Free`, which the trait row holds (R-Canon clause 7, R-NoAmbient clause 1). Trace `freed`.
//~ OUTCOME value ()
//~ TRACE freed
extern "C" fn rel(a: Int) -> Int with { Free } { event("freed"); a }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct G: destruct { n: Int } drop { let z = rel(self.n); }
struct W<U>: destruct { u: U }
canon<U> Consume<W<U>> = DropIt<W<U>>;
fn main[fr: Free]() -> Unit {
    with h = canon Consume<W<G>>[fr] { h.consume(W<G> { u: G { n: 1 } }) }
}
