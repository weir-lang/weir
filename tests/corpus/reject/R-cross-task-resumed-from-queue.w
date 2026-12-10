// corpus.md §5.R.1 R-cross-task-resumed-from-queue ❌ R-Spawn, R-Migrate: a task parks its continuation in a plain queue of a one-worker `cross` executor, a second task resumes it directly from there and then writes `y`, which the first reads once the worker runs it again; unchecked, the read races (decision 2600)
// Decision 2600 (kills `enter_cont`'s guard `s != back.strand` mutated to `false` and its `!=` mutated to `==`, decision 2550). `park` pushes the first task's continuation onto `q` and publishes it with a `Release` store; the second task's `kick` loads the flag with `Acquire`, pops the continuation and resumes it itself: no table handed it out, so it runs on the first task's strand, which acquires the resumer's clock, and the continuation the first task captures at `ex.yield()` carries that strand. The worker resumes that one after the second task wrote `y.v`, and the first task's read races with the write (statically, R-Spawn rejects the tasks' captures of `ex`, non-portable for its plain `q`, and of `y`, and R-Migrate holding `ex` across `park`). With either mutant the directly resumed continuation runs on the second task's strand, the one captured there carries it, and the read, on the writer's strand, is ordered after the write: value 1.
//~ ERROR R-Spawn @44
//~ ERROR R-Migrate @45
//~ ERROR R-Spawn @50
//~ ERROR R-Spawn @52
//~ UNCHECKED violation data-race
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op park() -> Unit;
    tail op kick() -> Unit;
    once op yield() -> Unit;
}
struct B: forget { v: Int }
handler Solo(s: Slots[Unit, once], mut q: Queue[Unit, once], flag: Atomic[Int]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once park() cont k { push(self.q, k); atomic_store(&self.flag, 1, Release) }
    tail kick() {
        if atomic_load(&self.flag, Acquire) == 1 {
            let k = pop(self.q);
            resume k(())
        } else {
            ()
        }
    }
    once yield() cont k { slot_push_ready(self.s, k) }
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
        drop_empty(self.q);
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    let y = B { v: 0 };
    with ex = Solo(slots[al](), queue(), atomic(0)) {
        ex.spawn(|| -> Unit {
            ex.park();
            ex.yield();
            let w = y.v;
            ()
        });
        ex.spawn(|| -> Unit {
            ex.kick();
            y.v = 1
        });
        ()
    };
    y.v
}
