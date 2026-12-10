// corpus.md §5.K.17 R-bound-quiet-drive-instance-kernel ❌ R-Bound: a `quiet` capability parameter supplied an instance whose `tail` clause resumes a queued continuation, a scheduling point (unseen code, decision 2181)
// Decision 3600 (T3): the body a `resume` drives is opaque (`Unseen::Opaque`), so its entry is a scheduling point, and outside a suspending clause the clause's effect keeps it: `Hq`'s signature has `sched`, which `hq`'s `quiet` bound refuses at `hq[m]`. A-bound-quiet-finally-drive-kernel is the neighbour that drives only in `finally`. The queue is never filled (unchecked: value ()).
//~ ERROR R-Bound @10
effect Qg { tail op go() -> Unit; }
handler Hq(mut q: Queue[Unit, once], mut n: Int) for Qg {
    tail go() { if self.n > 0 { self.n = 0; let k = pop(self.q); resume k(()) } else { () } }
    finally { drop_empty(self.q) }
}
pub fn hq[c: Qg quiet]() -> Unit { c.go() }
fn main() -> Unit { with m = Hq(queue(), 0) { hq[m]() } }
