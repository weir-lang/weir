// corpus.md §5.K.2 R-handler-cont-field ❌ R-Linear, R-ContCapture

// `k` moves into another handler's state, and no `finally` consumes it before its `with` ends. `k` moves into another handler's state, which must start fresh (R-ContCapture), which ends with its `with` without consuming it (R-Linear).
//~ ERROR R-Linear @9
//~ ERROR R-ContCapture @10
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
effect Nop { tail op nop() -> Unit; }
handler Hold(k: Cont[Unit, once]) for Nop { tail nop() { () } }
handler Stash for Park { once park() cont k { with h = Hold(k) { () } } }
fn main() -> Unit { with p = Stash { p.park() } }
//| handler Hold(k: Cont[Unit, once]) for Nop { tail nop() { () } }
//| once park() cont k { with h = Hold(k) { () } }
