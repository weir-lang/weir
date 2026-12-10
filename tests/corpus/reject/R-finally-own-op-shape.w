// corpus.md §5.K.80 R-finally-own-op-shape ❌ R-Escape: a `shared` handler's `finally` holds a payload borrow of `self.e` across a perform on its own capability, whose clause replaces `self.e`
// Entering the own capability's clauses from `finally` writes the fields the handler declares `mut` (R-SharedState), so it retires the variant nodes of `self` (R-ShapeStable clause 5, decision 768). A `shared` receiver takes no exclusive loan the entry would conflict with, so nothing else ended `p`. Shape monitor.
//~ ERROR R-Escape @9
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
effect E { tail op clear() -> Unit; }
handler H(mut e: Opt) for E shared {
    tail clear() { self.e = Empty }
    finally[c] { match &self.e { Full(p) => { c.clear(); let v = *p; () }, Empty => () } }
}
fn main() -> Unit { with h = H(Full(4)) { () } }
