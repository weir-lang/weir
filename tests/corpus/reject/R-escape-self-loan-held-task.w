// corpus.md §5.S.2 R-escape-self-loan-held-task ❌ R-Escape: a value holding a loan of its nested field moved into a `held` task of a `strict cross` executor (decision 10790)
// `move(s)` moves `s`, which depends on itself through the loan of `s.i.a` its field `b` holds (R-Store clause 1), into a task that runs from the executor's `finally`; the task's read of `*t.b` uses it (R-Escape clause 9). Rust refuses the move (E0505). Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @27
//~ ERROR R-Escape @31
//~ UNCHECKED violation object-liveness
struct I: forget { a: Int }
struct S: forget { i: I, b: &Int }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Run(q: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.q, task(f)) }
    finally {
        loop {
            if slot_next(self.q) {
                let k = slot_take(self.q);
                resume k(());
                slot_done(self.q)
            } else { break }
        };
        slot_drop(self.q)
    }
}
fn main[al: Alloc]() -> Int {
    let x = 0;
    let s = S { i: I { a: 41 }, b: &x };
    s.b = &s.i.a;
    with ex = Run(slots[al]()) {
        ex.spawn(move(s) || -> Unit {
            let t = s;
            if *t.b == 41 { event("41") } else { event("?") }
        })
    };
    0
}
