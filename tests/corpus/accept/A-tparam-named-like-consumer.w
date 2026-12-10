// corpus.md §5.V A-tparam-named-like-consumer ✅ W-Name A struct type parameter spelled like its `#[on_abort]` consumer function: the attribute names an item and the field a type, so neither reads the other (decision 3793; was R-tparam-named-like-consumer, W-Name since decision 271)
// The ambient violation decision 271 banned this spelling for was hole 3714, the consumer's capabilities instantiated under `Tx`'s parameter names whatever their spelling; with the consumer's own names it runs to its outcome, as does every type parameter of the corpus renamed after an item of its program (decision 3793's sweep).
//~ OUTCOME value 0
//~ TRACE abort-int
effect Sink<T> {
    tail op put(x: T) -> Unit;
}

struct G<T: copy>: destruct {
    v: T,
} drop[s: Sink<T>] { s.put(self.v) }

handler IntSink for Sink<Int> {
    tail put(x: Int) { event("abort-int") }
}

handler StrSink for Sink<Str> {
    tail put(x: Str) { event("inner-str") }
}

handler Catch for Throw {
    raise throw(m: Str) { 0 }
}

#[on_abort = abort_tx]
struct Tx<abort_tx: copy>: linear {
    v: abort_tx,
}

fn abort_tx<T: copy>[s: Sink<T>](tx: Tx<T>) -> Unit {
    let g = G<T> { v: tx.v };
    destroy g;
    discard tx
}

fn outer<T: copy>[si: Sink<Int>, t: Throw](x: T) -> Int {
    let tx = Tx<Int> { v: 1 };
    t.throw("boom") on_abort tx
}

fn main() -> Int {
    with si = IntSink {
        with ss = StrSink { with t = Catch { outer<Int>[si, t](7) } }
    }
}
