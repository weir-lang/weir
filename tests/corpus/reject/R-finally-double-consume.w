// corpus.md §5.K.5 R-finally-double-consume ❌ W-Move

// The second `drop_empty(self.q)` reads a moved field (object-liveness monitor). The second `drop_empty(self.q)` reads a field `finally` already moved out.
//~ ERROR W-Move @9
//~ UNCHECKED violation object-liveness
effect Nop { tail op nop() -> Unit; }
handler Holder(q: Queue[Unit, once]) for Nop {
    tail nop() { () }
    finally { drop_empty(self.q); drop_empty(self.q) }
}
fn main() -> Unit { with h = Holder(queue()) { h.nop() } }
//| finally { drop_empty(self.q); drop_empty(self.q) }
