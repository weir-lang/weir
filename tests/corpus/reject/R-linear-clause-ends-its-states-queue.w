// corpus.md §5.K.207 R-linear-clause-ends-its-states-queue ❌ R-Linear: a clause ends the queue of its state, which the `finally` ends again
// Found by the fuzzer, beside the self-hosted check.
//~ ERROR R-Linear @7
//~ UNCHECKED violation object-liveness
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { drop_empty(self.q); push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit { with s = Sched(queue()) { s.park() } }
