// corpus.md §5.K.17 A-bound-quiet-finally-drive-kernel ✅ R-Bound: an instance that resumes a queued continuation only in `finally` satisfies a `quiet` bound
// Decision 3600 (T3): an instance's `sched` is the OR of its clauses' own effects (`Precheck::sched`), and `finally` is not a clause: what it drives runs as the `with` ends, not where `c.go()` enters the instance. So `Hq` is quiet and `hq[m]` is accepted; R-bound-quiet-drive-instance-kernel drives in the `tail` clause instead.
//~ OUTCOME value ()
effect Qg { tail op go() -> Unit; }
handler Hq(mut q: Queue[Unit, once], mut n: Int) for Qg {
    tail go() { () }
    finally { if self.n > 0 { let k = pop(self.q); resume k(()) } else { () }; drop_empty(self.q) }
}
pub fn hq[c: Qg quiet]() -> Unit { c.go() }
fn main() -> Unit { with m = Hq(queue(), 0) { hq[m]() } }
