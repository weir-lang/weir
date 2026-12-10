// corpus.md §5.K.7 R-finally-helper-resume ❌ R-ContCapture

// `finally` passes `k` to `go`, which resumes it; the body re-enters `park`, which reads the moved `self.q` (object-liveness monitor). `go` resumes `k`, whose body re-enters `park`, which reads `self.q`; `finally` has moved it out. `k` crossed a call, so `go` does not own it (R-ContCapture).
//~ ERROR R-ContCapture @7
//~ UNCHECKED violation object-liveness
effect Park { once op park() -> Unit; }
fn go(k: Cont[Unit, once]) -> Unit { resume k(()) }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally {
        let q = self.q;
        let k = pop(q);
        go(k);
        drop_empty(q)
    }
}
fn main() -> Unit { with s = Sched(queue()) { s.park(); s.park() } }
//| fn go(k: Cont[Unit, once]) -> Unit { resume k(()) }
//| finally { let q = self.q; let k = pop(q); go(k); drop_empty(q) }
