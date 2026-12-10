// corpus.md §5.K.4 R-handler-queue-empty-left ❌ R-Linear

// Linear handler state must be consumed by `finally`, even when the queue is empty (linear monitor).
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
effect Nop { tail op nop() -> Unit; }
handler Holder(q: Queue[Unit, once]) for Nop { tail nop() { () } }
fn main() -> Unit { with h = Holder(queue()) { h.nop() } }
//| handler Holder(q: Queue[Unit, once]) for Nop { tail nop() { () } }
