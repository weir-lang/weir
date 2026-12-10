// corpus.md §5.R.1 R-cross-tasks-one-worker-plain-default ❌ R-Spawn: two tasks of a one-worker `cross` executor tick a plain counter; unchecked, the race shows on the one path (decision 2550)
// `Solo` runs its tasks on one worker, `main`'s, with no `par`. `Counter` writes `self.n` plainly, so its token is affine (R-SharedState), and tasks of a `cross` handler may not capture it: R-Spawn checks them as running on any worker. Before decision 2550 the data-race monitor ordered the two ticks by the one worker's program order and no path raced; each task now runs on a strand of its own, ordered with the other only through the table, so the second tick races with the first. Data-race monitor.
//~ ERROR R-Spawn @27
//~ ERROR R-Spawn @28
//~ UNCHECKED violation data-race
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
