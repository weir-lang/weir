// corpus.md §5.K.5 R-finally-branch-consume ❌ R-Linear

// `finally` consumes `self.q` on one branch only (linear monitor).
//~ ERROR R-Linear @9
//~ UNCHECKED violation linear
effect Nop { tail op nop() -> Unit; }
handler Holder(q: Queue[Unit, once], b: Bool) for Nop {
    tail nop() { () }
    finally { if self.b { drop_empty(self.q) } else { () } }
}
fn main() -> Unit { with h = Holder(queue(), false) { h.nop() } }
//| finally { if self.b { drop_empty(self.q) } else { () } }
