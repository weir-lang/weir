// corpus.md §5.K.80 A-finally-own-op-no-mut ✅ R-ShapeStable: R-finally-own-op-shape with no `mut` field: the own clauses write no state, so the payload borrow survives the perform
// Read from the declaration (design Principle 5): a handler that declares no `mut` field has clauses that write no `self` place. Value `()`.
//~ OUTCOME value ()
enum Opt: forget copy { Full(Int), Empty }
effect E { tail op clear() -> Unit; }
handler H(e: Opt) for E shared {
    tail clear() { () }
    finally[c] { match &self.e { Full(p) => { c.clear(); let v = *p; () }, Empty => () } }
}
fn main() -> Unit { with h = H(Full(4)) { () } }
