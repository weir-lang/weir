// corpus.md §5.R.1 R-local-handler-task-ticks ❌ R-Held: a non-`cross` handler's clause makes `task(f)`; unchecked, its one worker runs the two tasks, which tick one plain counter, in its program order: no race
// Decision 3185 (kills `race.rs` `task_table`'s guard `dispatch == Dispatch::Cross` → `true`, decision 2550, whose accept-case kill decisions 2640 and 2680 made equal). Only a `cross` handler's tasks run on strands of their own, from which a worker's release toward one task leaves the others' out; the mutant gave these strands too, so the second tick raced with the first. Unchecked, value 2 on the one path.
//~ ERROR R-Held @12
//~ UNCHECKED outcome
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
effect Tick { tail op tick() -> Unit; tail op get() -> Int; }
handler Counter(mut n: Int) for Tick shared {
    tail tick() { self.n = self.n +% 1 }
    tail get() { self.n }
}
handler Local(s: Slots[Unit, once]) for Exec {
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
fn main[al: Alloc]() -> Int {
    with c = Counter(0) {
        with ex = Local(slots[al]()) {
            ex.spawn(|| -> Unit { c.tick() });
            ex.spawn(|| -> Unit { c.tick() })
        };
        c.get()
    }
}
