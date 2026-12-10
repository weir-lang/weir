// corpus.md §5.K.6 A-finally-refill-field ✅ R-Linear

// Storing into a moved-out `self` field re-initialises it. Storing into a moved-out `self` field re-initialises it; `finally` consumes the new queue.
//~ OUTCOME value ()
effect Nop { tail op nop() -> Unit; }
handler Holder(mut q: Queue[Unit, once]) for Nop {
    tail nop() { () }
    finally { let q = self.q; drop_empty(q); self.q = queue(); drop_empty(self.q) }
}
fn main() -> Unit { with h = Holder(queue()) { h.nop() } }
//| finally { let q = self.q; drop_empty(q); self.q = queue(); drop_empty(self.q) }
