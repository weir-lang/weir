// corpus.md §5.V A-canonical-consumer-own-tparams ✅ R-Canonical
// A canonical consumer is called at its struct's type arguments, which instantiate the consumer's own type parameters, however the struct spells its: `abort_pair<B, A>` takes `Pair<B, A>`, so at `Pair<Int, Str>` its `Sink<B>` is `Sink<Int>`, the one in scope at the guard (hole 3714: the interpreter instantiated it under `Pair`'s names, `Sink<Str>`, and fired the ambient monitor).
//~ OUTCOME value 0
//~ TRACE abort-int
effect Sink<T> { tail op put(x: T) -> Unit; }
handler IntSink for Sink<Int> { tail put(x: Int) { event("abort-int") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = abort_pair]
struct Pair<A: copy, B: copy>: linear { a: A, b: B }
fn abort_pair<B: copy, A: copy>[s: Sink<B>](p: Pair<B, A>) -> Unit {
    s.put(p.a);
    discard p
}
fn main() -> Int {
    with si = IntSink {
        with t = Catch {
            let p = Pair<Int, Str> { a: 1, b: "x" };
            t.throw("boom") on_abort p
        }
    }
}
