// corpus.md §5.K.4 R-clause-moves-linear-field ❌ R-Linear

// A clause cannot move a linear field out of handler state; only `finally` may.
//~ ERROR R-Linear @7
effect Park { once op park() -> Unit; }
handler Holder(q: Queue[Unit, once]) for Park {
    once park() cont k { let q = self.q; push(q, k); let j = pop(q); drop_empty(q); resume j(()) }
    finally { drop_empty(self.q) }
}
fn main() -> Unit { with h = Holder(queue()) { h.park() } }
//| once park() cont k { let q = self.q; push(q, k); let j = pop(q); drop_empty(q); resume j(()) }
