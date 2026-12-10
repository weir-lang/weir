// corpus.md §5.R.1 A-cross-nested-task-spawns-outer ✅ A task of an inner `cross` executor spawns a task of the outer one, which reads what the outer `with` body wrote before it installed the inner executor: ordered by the spawns, so no race (decision 2640)
// The outer body is a task of `outer` once `outer.wait()` has suspended it, and it writes `b.v` on its own strand; the inner task, started by that strand as `ex`'s worker, knows the write, and the task it spawns on `outer` knows what it does. Only a worker of `outer`, a strand that took one of its tasks, hands a task of `outer` nothing of `outer`'s other tasks; leaving that out of every strand's release toward a task of `outer` made this read race with the body's write (mutation fuzzer, seed 20261101, mutants 161340 and 169703 of R-held-literal-task-outer-write, against a first version of the change). Value 5 on the one path.
//~ OUTCOME value 5
//~ EVERY value 5
//~ TRACE saw5
effect Exec {
    once op wait() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Solo(s: Slots[Unit, once]) for Exec shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
struct B: forget { v: Int }
fn main[al: Alloc]() -> Int {
    let b = B { v: 1 };
    with outer = Solo(slots[al]()) {
        outer.wait();
        b.v = 5;
        with ex = Solo(slots[al]()) {
            ex.spawn(|| -> Unit {
                outer.spawn(|| -> Unit { if b.v == 5 { event("saw5") } else { event("saw1") } })
            });
            ()
        }
    };
    b.v
}
