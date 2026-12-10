// corpus.md §5.K.6 R-finally-resume-moved-field ❌ W-Move

// Resuming `k` re-runs the body, whose second `park` re-enters the clause that pushes to `self.q`, already moved out by `finally` (object-liveness monitor).
//~ ERROR W-Move @12
//~ UNCHECKED violation object-liveness
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally {
        let q = self.q;
        let k = pop(q);
        resume k(());
        drop_empty(q)
    }
}
fn main() -> Unit { with s = Sched(queue()) { s.park(); s.park() } }
//| finally { let q = self.q; let k = pop(q); resume k(()); drop_empty(q) }
