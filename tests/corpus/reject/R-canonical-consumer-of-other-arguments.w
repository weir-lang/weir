// corpus.md §5.K.207 R-canonical-consumer-of-other-arguments ❌ W-Type: the consumer of `Pair<Int, Str>` is called as `abort_pair<Int, Str>`, which takes a `Pair<Int, Int>`
// Found by the fuzzer, beside the self-hosted check, which read the consumer's type arguments off its parameter and said nothing where none fit.
//~ ERROR W-Type @13
effect Sink<T> { tail op put(x: T) -> Unit; }
handler IntSink for Sink<Int> { tail put(x: Int) { event("abort-int") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = abort_pair]
struct Pair<A: copy, B: copy>: linear { a: A, b: B }
fn abort_pair<B: copy, A: copy>[s: Sink<B>](p: Pair<B, B>) -> Unit { s.put(p.a); discard p }
fn main() -> Int {
    with s = IntSink { with t = Catch {
        let p = Pair<Int, Str> { a: 1, b: "x" };
        t.throw("boom") on_abort p
    } }
}
