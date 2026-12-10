// corpus.md §5.R.1 R-cross-literal-leaves-two-tasks ❌ R-Spawn, R-Loan: a closure literal, run only by a callee, hands two tasks to a one-worker `cross` executor, the second reading `b` through a borrow; the `with` body then yields and writes `b`; unchecked, the write races with the task's read
// Decision 3185 (kills `eff.rs` `Task::same` → `true` and its `==` → `!=`, decision 2720). The literal's body leaves both task records to `main` (R-Held clause 6), which holds them from the literal on: the second, not the first, holds `&b` until the `with` ends, so `b = 5` is R-Spawn and the loan's end R-Loan. On the one path the worker runs both tasks, then the body, whose task strand knows nothing of the second task's read.
//~ ERROR R-Spawn @33
//~ ERROR R-Loan @34
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield() -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
        slot_drop(self.s)
    }
}
fn run(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> Int {
    let b = 2;
    with ex = Solo(slots[al]()) {
        let rb = &b;
        run(|| -> Unit {
            ex.spawn(|| -> Unit { () });
            ex.spawn(|| -> Unit { let y = *rb; () })
        });
        ex.yield();
        b = 5
    };
    b
}
