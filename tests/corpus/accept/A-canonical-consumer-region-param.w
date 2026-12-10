// corpus.md §5.V A-canonical-consumer-region-param ✅ R-Canonical
// A canonical consumer declaring a region parameter before its type parameters: the struct's type arguments instantiate its type parameters only, so `Sink<B>` is `Sink<Int>` everywhere; native lowering zipped them with every parameter, region ones included, looked for `Sink<Str>` and left the native slice (decision 3791; `tests/native.rs` builds every accept case).
//~ OUTCOME value 0
//~ TRACE abort-int
effect Sink<T> { tail op put(x: T) -> Unit; }
handler IntSink for Sink<Int> { tail put(x: Int) { event("abort-int") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = abort_pair]
struct Pair<A: copy, B: copy>: linear { a: A, b: B }
fn abort_pair<r: region, B: copy, A: copy>[s: Sink<B>](p: Pair<B, A>) -> Unit {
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
