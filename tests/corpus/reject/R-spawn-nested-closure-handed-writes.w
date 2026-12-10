// corpus.md §5.K.65 R-spawn-nested-closure-handed-writes ❌ R-Spawn: a task's closure hands on a captured closure that writes `b`, which the executor's body reads while the task may run
// `g` never calls `w`: it hands it to `run`, so `g`'s writes are `w`'s, renamed into `g`'s captures where `g` is written (`ClosureSig::remap`, `CapWrite::renamed`), and the task running `g` writes `b` beside the body's read after it suspended on the executor (decision 740; kills `replace CapWrite::renamed with None`). Unchecked: violation data-race.
//~ ERROR R-Spawn @35
//~ UNCHECKED violation data-race
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
fn run(f: fn() -> Unit) -> Unit { f() }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = 0;
    let w = || -> Unit { b = 1 };
    let g = || -> Unit { run(w) };
    with m = Exec[th](slots[al]()) {
        m.spawn(|| -> Unit { g() });
        m.yield_now();
        let y = b;
        ()
    };
    b
}
