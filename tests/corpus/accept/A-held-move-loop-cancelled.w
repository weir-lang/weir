// corpus.md §5.R.3 A-held-move-loop-cancelled ✅ Literals in a loop move a fresh value each into their tasks; an executor that cancels its second and fifth continuations cancels one task before it starts (its guard runs) and one at a suspension (the body's `on_abort` runs) (R-Held clauses 4, 9; decision 1200; value 4)
// Each task compares its moved `t.n` with its moved copy of `i`: both are the values at its literal, though the loop reuses the literal's environment (natively, `task(f)` copies it into the task's frame).
//~ OUTCOME value 4
//~ TRACE step, guard, step, step, cancelled, same, same
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op step() -> Unit;
}
handler Half(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once step() cont k { event("step"); slot_push_ready(self.s, k) }
    finally {
        let n = 0;
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                n = n +% 1;
                if n == 2 { cancel k } else if n == 5 { cancel k } else { resume k(()) };
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
struct Tok: linear { n: Int }
fn main[al: Alloc]() -> Int {
    let i = 0;
    with ex = Half(slots[al]()) {
        loop {
            if i == 4 {
                break
            } else {
                let t = Tok { n: i };
                ex.spawn(move(t on_abort { event("guard"); discard t }, i) || -> Unit {
                    ex.step() on_abort { event("cancelled"); discard t };
                    if t.n == i { event("same") } else { event("differ") };
                    discard t
                });
                i = i +% 1
            }
        }
    };
    i
}
