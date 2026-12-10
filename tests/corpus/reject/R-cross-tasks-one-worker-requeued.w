// corpus.md §5.R.1 R-cross-tasks-one-worker-requeued ❌ R-Spawn: R-cross-tasks-one-worker-plain-default with a `finally` that runs the first task, then takes the second and readies it again before running it; unchecked, the race still shows on the one path (decision 2640)
// The worker knows what the first task did once its `resume` returns (`resume` is a call), but readying or resuming the second hands that on to it no more than a second worker would: two tasks one worker runs are ordered only through their table. With the readying carrying the worker's whole clock the second tick would follow the first and no path would race. Data-race monitor.
//~ ERROR R-Spawn @37
//~ ERROR R-Spawn @38
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { () };
        if slot_next(self.s) {
            let k = slot_take(self.s);
            slot_push_ready(self.s, k);
            slot_done(self.s)
        } else { () };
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
effect Tick { tail op tick() -> Unit; }
handler Counter(mut n: Int) for Tick shared { tail tick() { self.n = self.n +% 1 } }
fn main[al: Alloc]() -> Int {
    with c = Counter(0) {
        with ex = Solo(slots[al]()) {
            ex.spawn(|| -> Unit { c.tick() });
            ex.spawn(|| -> Unit { c.tick() });
            ()
        }
    };
    0
}
