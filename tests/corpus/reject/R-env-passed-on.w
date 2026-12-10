// corpus.md §5.K.6 R-env-passed-on ❌ R-Envelope

// `outer(g)` passes `g` on to `inner`, whose envelope excludes A while `tx` is live (linear monitor).
//~ ERROR R-Envelope @11
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct Tx: linear {}
fn rollback(tx: Tx) -> Unit { event("rollback"); discard tx }
fn inner(g: fn() -> Unit) -> Unit { let tx = Tx {}; g(); rollback(tx) }
fn outer(g: fn() -> Unit) -> Unit { inner(g) }
fn main() -> Unit { with t = Catch { outer(|| -> Unit { t.throw("x") }) } }
//| fn inner(g: fn() -> Unit) -> Unit { let tx = Tx {}; g(); rollback(tx) }
//| fn outer(g: fn() -> Unit) -> Unit { inner(g) }
