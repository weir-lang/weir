// corpus.md §5.K.7 R-finally-closure-resume ❌ R-ContCapture, W-Move

// As R-finally-helper-resume, through a closure (object-liveness monitor). As R-finally-helper-resume, with the resume inside a closure (R-ContCapture: `k` crossed the closure boundary, so it is foreign).
//~ ERROR R-ContCapture @13
//~ ERROR W-Move @13
//~ UNCHECKED violation object-liveness
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally {
        let q = self.q;
        let k = pop(q);
        let go = |c: Cont[Unit, once]| -> Unit { resume c(()) };
        go(k);
        drop_empty(q)
    }
}
fn main() -> Unit { with s = Sched(queue()) { s.park(); s.park() } }
