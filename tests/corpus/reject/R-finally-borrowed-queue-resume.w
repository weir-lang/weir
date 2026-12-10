// corpus.md §5.K.7 R-finally-borrowed-queue-resume ❌ R-ContCapture

// `go(&mut q)` pops a continuation through the borrow and resumes it (object-liveness monitor). `go` gets `&mut q`, pops a continuation through the borrow and resumes it; the body re-enters `park`, which reads the moved `self.q` (R-ContCapture: a queue reached through a borrow is foreign).
//~ ERROR R-ContCapture @7
//~ UNCHECKED violation object-liveness
effect Park { once op park() -> Unit; }
fn go(q: &mut Queue[Unit, once]) -> Unit { let k = pop(q); resume k(()) }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally {
        let q = self.q;
        go(&mut q);
        drop_empty(q)
    }
}
fn main() -> Unit { with s = Sched(queue()) { s.park(); s.park() } }
//| fn go(q: &mut Queue[Unit, once]) -> Unit { let k = pop(q); resume k(()) }
//| finally { let q = self.q; go(&mut q); drop_empty(q) }
