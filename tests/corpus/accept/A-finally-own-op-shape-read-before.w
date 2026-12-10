// corpus.md §5.K.80 A-finally-own-op-shape-read-before ✅ R-ShapeStable: R-finally-own-op-shape's neighbour: `finally` reads `*p` before it performs `c.clear()`
// The borrow is dead at the perform. Value `()`.
//~ OUTCOME value ()
enum Opt: forget copy { Full(Int), Empty }
effect E { tail op clear() -> Unit; }
handler H(mut e: Opt) for E shared {
    tail clear() { self.e = Empty }
    finally[c] { match &self.e { Full(p) => { let v = *p; c.clear(); () }, Empty => () } }
}
fn main() -> Unit { with h = H(Full(4)) { () } }
