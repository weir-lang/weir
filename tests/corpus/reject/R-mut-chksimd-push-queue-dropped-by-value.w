// corpus.md §5.K.194 R-mut-chksimd-push-queue-dropped-by-value ❌ W-Move: `push(self.q, …)` in `finally` whose continuation operand drops the queue `self.q`; unchecked, the push reads the moved queue (decision 3887)
// Decision 3887's audit: `push` resolved its queue before its value operand ran and never again; a queue the operand moved is now a use of a moved value.
//~ ERROR W-Move @8
//~ UNCHECKED violation object-liveness
effect Get { once op get() -> Int; }
handler Later(mut q: Queue[Int, once]) for Get {
    once get() cont k { push(self.q, k) }
    finally { let k = pop(self.q); push(self.q, { drop_empty(self.q); k }) }
}
fn main() -> Unit { with g = Later(queue()) { let n = g.get(); () } }
