// corpus.md §5.K.168 A-consumer-included-effect ✅ `Tx`'s canonical consumer `rollback[x: P]` runs at `c.q(9)`'s abort, and the innermost capability in scope is `h: A` with `effect A : P`: it is a `P` capability (W-Cap clauses 6–7)
// Decision 2823. The checker and the run time resolved the consumer's `P` to `h` (inclusion); native lowering took only an exact effect and left the program outside its slice (`no `P` capability for `rollback`` at ab613238). Value 0, trace `p`.
//~ OUTCOME value 0
//~ TRACE p
effect P { tail op p() -> Unit; }
effect A : P { tail op a() -> Unit; }
handler HA for A { tail p() { event("p") } tail a() { () } }
effect Q { fallible op q(n: Int) -> Int; }
handler HQ for Q { fallible q(n: Int) { if n > 5 { abort(0) } else { n } } }
#[on_abort = rollback]
struct Tx: linear {}
fn rollback[x: P](tx: Tx) -> Unit { x.p(); discard tx }
fn main() -> Int {
    with h = HA {
        with c = HQ {
            let tx = Tx {};
            let n = c.q(9) on_abort tx;
            discard tx;
            n
        }
    }
}
