// corpus.md §5.S R-finally-store-foreign-queue ❌ R-ContCapture

// `finally` refills `self.q` with `m.mk()`, a foreign queue from an op result: a store into handler state must be the handler's own or fresh, since what is later popped from `self.q` counts as owned (Owners, decision 145). Conservative: this queue is empty. No monitor.
//~ ERROR R-ContCapture @10
effect Park { once op park() -> Unit; }
effect Mk { tail op mk() -> Queue[Unit, once]; }
handler M for Mk { tail mk() { queue() } }
handler Sched[m: Mk](mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let q = self.q; drop_empty(q); self.q = m.mk(); drop_empty(self.q) }
}
fn main() -> Unit { with m = M { with s = Sched[m](queue()) { () } } }
