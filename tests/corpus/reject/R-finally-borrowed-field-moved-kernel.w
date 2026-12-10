// corpus.md §5.K.6 R-finally-borrowed-field-moved-kernel ❌ R-Escape

// R-finally-borrowed-field-moved inside Kernel W: a payload borrow of `self.e` depends on that field, which `let t = self.e` moves out before `p` is read. `KW.check` gave `&self.f` the state's node but not the field's (decision 858). Object-liveness monitor.
//~ ERROR R-Escape @10
//~ UNCHECKED violation object-liveness
enum Opt: forget { Full(Int), Empty }
effect E { tail op go() -> Unit; }
handler H(e: Opt) for E {
    tail go() { () }
    finally[c] { match &self.e { Full(p) => { let t = self.e; let v = *p; () }, Empty => () } }
}
fn main() -> Unit { with h = H(Full(4)) { () } }
