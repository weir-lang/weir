// corpus.md §5.F A-closure-moved-held-task-numbering ✅ a closure holding a nested closure literal and a capture of `main`'s, moved into a `cross` executor's held task, which calls it
// The task's body runs `g`'s literal by name in its own numbering: `move(g)` declares `g` there with its literal renamed, its nested literal and its capture of `z7` included, as a captured closure's is (decision 6863; before it the body read `g`'s literal in `main`'s numbering and panicked past seven locals). Formerly A-migrate-closure-frame-moved-shared, whose nested literal was a child spawned on a captured nursery, a vehicle.
//~ OUTCOMES value 0 | halt "the executor cancelled the task"
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Run(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    let z1 = 0; let z2 = 0; let z3 = 0; let z4 = 0; let z5 = 0; let z6 = 0; let z7 = 0;
    let g = || -> Unit { let h = || -> Unit { hop() }; h(); let v = z7; () };
    with ex = Run(slots[al]()) { ex.spawn(move(g) || -> Unit { g() }) };
    0
}
