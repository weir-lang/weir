// corpus.md §5.K.207 R-canonical-cap-hidden ❌ R-Canonical: the innermost `Sink` in scope is hidden by another capability of its name, so no guard can give it to the consumer
//~ ERROR R-Canonical @15
//~ UNCHECKED outcome
effect Sink { tail op put() -> Unit; }
effect Other { tail op other() -> Unit; }
handler S for Sink { tail put() { event("put") } }
handler O for Other { tail other() { () } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
#[on_abort = undo]
struct Tx: linear {}
fn undo[s: Sink](t: Tx) -> Unit { s.put(); discard t }
fn main() -> Int {
    with s = S { with t = Catch { with s = O {
        let x = Tx {};
        t.throw("boom") on_abort x
    } } }
}
