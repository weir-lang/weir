// corpus.md §5.M.2 R-canonical-consumer-own-tparams-cap-missing ❌ R-Canonical
// The canonical consumer `abort_pair<B, A>` of `Pair<Int, Str>` needs `Sink<B>` at its own `B = Int`, and the guard has only `Sink<Str>`, which `Pair`'s own `B` names (ambient monitor; hole 3714: the interpreter instantiated the consumer under `Pair`'s names and ran `StrSink`).
//~ ERROR R-Canonical @18
//~ UNCHECKED violation ambient
effect Sink<T> { tail op put(x: T) -> Unit; }
handler StrSink for Sink<Str> { tail put(x: Str) { event("abort-str") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = abort_pair]
struct Pair<A: copy, B: copy>: linear { a: A, b: B }
fn abort_pair<B: copy, A: copy>[s: Sink<B>](p: Pair<B, A>) -> Unit {
    s.put(p.a);
    discard p
}
fn main() -> Int {
    with ss = StrSink {
        with t = Catch {
            let p = Pair<Int, Str> { a: 1, b: "x" };
            t.throw("boom") on_abort p
        }
    }
}
