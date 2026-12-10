// corpus.md §5.U R-finally-return-skips-field ❌ R-Linear
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear

// `return` inside `finally` before consuming linear handler state `self.l` leaves the field unconsumed when `with` finishes (R-Linear).
struct L: linear { x: Int }
effect E { tail op ping() -> Unit; }
handler H(l: L) for E { tail ping() { () } finally { return () } }
fn main() -> Int {
    with h = H(L { x: 1 }) { h.ping() };
    0
}
