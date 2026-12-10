// corpus.md §5.L.5 R-finally-own-exec-held-task-literal ❌ R-Escape, W-Move
// As R-finally-own-op-held-task-literal with the own capability the executor: `P`'s `finally` hands itself, through a literal `apply` runs, a task performing `c.get()`, which reads `self.b` when the loop below drives it, after `finally` destroyed `self.b`. The literal's record reaches `finally` (decision 1848), where the own capability's `with` is not in the code holding it, so the task may depend only on the instance (R-Held clause 10), and in `finally` it depends on the `self` fields the clauses read: R-Escape at the hand-over, as the direct `c.spawn(…)` is (decision 2720); the drive is W-Move. Object-liveness monitor.
//~ ERROR R-Escape @12
//~ ERROR W-Move @16
//~ UNCHECKED violation object-liveness
struct B: destruct { n: Int } drop { event("b") }
effect ExecGet { tail op spawn(f: held fn() -> Unit) -> Unit; tail op get() -> Int; }
handler P(s: Slots[Unit, once], b: B) for ExecGet shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    tail get() { self.b.n }
    finally[c] {
        apply(|| -> Unit { c.spawn(|| -> Unit { let v = c.get(); event("task") }) });
        let x = self.b;
        destroy x;
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
fn apply(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> Int { with c = P(slots[al](), B { n: 3 }) { let v = c.get(); () }; 0 }
