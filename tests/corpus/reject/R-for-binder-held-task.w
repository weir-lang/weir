// corpus.md §5.U R-for-binder-held-task ❌ R-Escape: a `held` task made in a counted `for`'s iteration captures a borrow of the binder `i`, and runs after the binder's scope ends
// Decision 3665 (hole, found by review during the R-Escape simplification attempt, decision 3660). The binder's scope ended on the normal path with no scope-end check either: the body block's end judges only its own `let`s, and the back edge (`iteration_end`) only holders declared before the loop, while the task is declared in the `with`'s scope during the iteration.
//~ ERROR R-Escape @25
//~ UNCHECKED violation cont-capture
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Run(s: Slots[Unit, once]) for Exec shared strict cross {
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
    with ex = Run(slots[al]()) {
        for i in 7..8 {
            let r = &i;
            ex.spawn(move() || -> Unit { let v = *r; () });
        };
        ()
    };
    0
}
