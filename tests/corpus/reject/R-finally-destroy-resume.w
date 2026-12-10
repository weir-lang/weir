// corpus.md §5.K.7 R-finally-destroy-resume ❌ R-ContCapture

// `destroy w` runs drop glue that resumes the continuation `w` holds (object-liveness monitor). `W`'s drop glue resumes `k`, whose body re-enters `park` (R-ContCapture: `k` inside `w` is foreign to the drop glue).
//~ ERROR R-ContCapture @6
//~ UNCHECKED violation object-liveness
struct W: destruct { k: Cont[Unit, once] } drop { let k = self.k; resume k(()) }
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally {
        let q = self.q;
        let w = W { k: pop(q) };
        destroy w;
        drop_empty(q)
    }
}
fn main() -> Unit { with s = Sched(queue()) { s.park(); s.park() } }
//| struct W: destruct { k: Cont[Unit, once] } drop { let k = self.k; resume k(()) }
