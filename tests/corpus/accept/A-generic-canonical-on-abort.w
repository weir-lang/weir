// corpus.md §5.V A-generic-canonical-on-abort ✅ R-OnAbort
// A generic linear struct `#[on_abort = abort_tx] struct Tx<T: copy>: linear` passes its runtime type arguments `self.objs[o].targs` to the canonical consumer `abort_tx<T>` during unwind, and `subst_ty_env` keeps the innermost binding of shadowed type parameter `T` when resolving nested generic calls.
//~ OUTCOME value 0
//~ TRACE inner-str, abort-int
effect Sink<T> { tail op put(x: T) -> Unit; }
struct G<T: copy>: destruct { v: T } drop[s: Sink<T>] { s.put(self.v) }
handler IntSink for Sink<Int> { tail put(x: Int) { event("abort-int") } }
handler StrSink for Sink<Str> { tail put(x: Str) { event("inner-str") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = abort_tx]
struct Tx<T: copy>: linear { v: T }
fn abort_tx<T: copy>[s: Sink<T>](tx: Tx<T>) -> Unit {
    let g = G<T> { v: tx.v };
    with ss = StrSink {
        destroy g
    };
    discard tx
}
fn inner<T: copy>[s: Sink<T>](g: G<T>) -> Unit {
    with si = IntSink {
        destroy g
    }
}
fn outer<T: copy>[si: Sink<Int>, ss: Sink<Str>, t: Throw](x: T) -> Int {
    let f = || -> Unit { inner<Str>[ss](G<Str> { v: "ok" }) };
    f();
    let tx = Tx<Int> { v: 1 };
    t.throw("boom") on_abort tx
}
fn main() -> Int {
    with si = IntSink {
        with ss = StrSink {
            with t = Catch {
                outer<Int>[si, ss, t](7)
            }
        }
    }
}
