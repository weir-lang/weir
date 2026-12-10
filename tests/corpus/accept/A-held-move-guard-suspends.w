// corpus.md §5.R.3 A-held-move-guard-suspends ✅ A task cancelled before it starts runs its `move(…)` list's guards first entry first, a block guard that suspends on the executor and a canonical one, and skips an unguarded `copy` entry (R-Held clause 9; decision 1200; value 5, trace `step, guard, rollback`)
// The guard of `t` performs `ex.step`, which suspends the cancelled task: natively the task's first step with the cancel flag runs its start guards in the task's frame, and the drive resumes them like a body before the cancel unwinds to the `with`; `tx on_abort tx` then runs `rollback`.
//~ OUTCOME value 5
//~ TRACE step, guard, rollback
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    linear op step() -> Unit;
}
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    linear step() cont k { event("step"); resume k(()) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                cancel k;
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
#[on_abort = rollback]
struct Tx: linear { n: Int }
fn rollback(tx: Tx) -> Unit { event("rollback"); discard tx }
struct Tok: linear { n: Int }
fn main[al: Alloc]() -> Int {
    let t = Tok { n: 1 };
    let tx = Tx { n: 2 };
    let m = 5;
    with ex = Drain(slots[al]()) {
        ex.spawn(move(t on_abort { ex.step(); event("guard"); discard t }, m, tx on_abort tx) || -> Unit {
            event("ran");
            discard t;
            discard tx
        })
    };
    m
}
