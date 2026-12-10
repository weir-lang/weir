// corpus.md §5.K.147 A-held-move-copy-capture-copied ✅ R-Held: a task with a two-entry `move(…)` list reads a copy capture it does not move, which the spawning code writes after the spawn: the task reads the value at its literal
// `x` is not in the list, so it is captured by value, at the spawn (R-Held clause 3), and `finally` runs the task after `x = 2`: trace `one`; the moved copy `m` is the task's own (decision 1131; value 2, trace `one, m`). (kills `src/interp.rs` `replace == with != in M::hold_args`, which leaves `x` the frame's cell, so the task reads 2; `src/check/calls.rs` `replace == with != in Checker::check_closure`'s moved-local guard, which captures no local but the moved ones, so `x` is not in scope; `src/check/expr.rs` `replace == with != in Checker::moved_captures`, which takes `m` for a second move of `t`)
//~ OUTCOME value 2
//~ TRACE one, m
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
struct Tok: linear { n: Int }
fn main[al: Alloc]() -> Int {
    let t = Tok { n: 1 };
    let x = 1;
    let m = 5;
    with ex = Run(slots[al]()) {
        ex.spawn(move(t on_abort { discard t }, m) || -> Unit {
            if x == 1 { event("one") } else { event("two") };
            if m == 5 { event("m") } else { () };
            discard t
        });
        x = 2
    };
    x
}
