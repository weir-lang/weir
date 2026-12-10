// corpus.md §5.V A-canonical-consumer-own-tparams-both ✅ R-Canonical
// With both `Sink<Int>` and `Sink<Str>` in scope at the guard, the canonical consumer `abort_pair<B, A>` of `Pair<Int, Str>` is supplied `Sink<B>` at its own `B = Int`, as the checker's call `abort_pair<Int, Str>[si](p)` is: the interpreter instantiated it under `Pair`'s names and ran `StrSink` instead (hole 3714).
//~ OUTCOME value 0
//~ TRACE abort-int
effect Sink<T> { tail op put(x: T) -> Unit; }
handler IntSink for Sink<Int> { tail put(x: Int) { event("abort-int") } }
handler StrSink for Sink<Str> { tail put(x: Str) { event("abort-str") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = abort_pair]
struct Pair<A: copy, B: copy>: linear { a: A, b: B }
fn abort_pair<B: copy, A: copy>[s: Sink<B>](p: Pair<B, A>) -> Unit {
    s.put(p.a);
    discard p
}
fn main() -> Int {
    with si = IntSink {
        with ss = StrSink {
            with t = Catch {
                let p = Pair<Int, Str> { a: 1, b: "x" };
                t.throw("boom") on_abort p
            }
        }
    }
}
