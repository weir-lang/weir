// corpus.md §5.R.1 A-cross-tasks-one-worker-atomic ✅ R-cross-tasks-one-worker-plain-default with a `Cell` the tasks share through `Release`/`Acquire`, and `main` writing what one task read once the executor has run it: no race (decision 2550)
// The first task reads `b.v` on its own strand and publishes it by a `Release` store; the second loads it with `Acquire`. `main` writes `b.v` after the `with`, ordered after the first task's read only by the task's end, which the table carries to `finally`'s last `slot_next`, the one that finds it idle (without that edge the write would race). Value 2 on the one path, the second task running after the first.
//~ OUTCOME value 2
//~ EVERY value 2
//~ TRACE seen
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared strict cross {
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
effect Pub { tail op put(v: Int) -> Unit; tail op peek() -> Int; }
handler Cell(v: Atomic[Int]) for Pub shared {
    tail put(v: Int) { atomic_store(&self.v, v, Release) }
    tail peek() { atomic_load(&self.v, Acquire) }
}
struct B: forget { v: Int }
fn main[al: Alloc]() -> Int {
    let b = B { v: 5 };
    with c = Cell(atomic(0)) {
        with ex = Solo(slots[al]()) {
            ex.spawn(|| -> Unit { let r = &b; c.put(r.v) });
            ex.spawn(|| -> Unit { if c.peek() == 5 { event("seen") } else { event("not yet") } });
            ()
        }
    };
    b.v = 2;
    b.v
}
