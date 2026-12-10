// corpus.md §5.K.2 R-handler-queue-left ❌ R-Linear

// Linear handler state must be consumed by `finally`; this handler has none, so the queue would die holding `k`.
//~ ERROR R-Linear @7
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
handler Holder(mut q: Queue[Unit, once]) for Park { once park() cont k { push(self.q, k) } }
fn main() -> Unit { with p = Holder(queue()) { p.park() } }
//| handler Holder(q: Queue[Unit, once]) for Park { once park() cont k { push(self.q, k) } }
