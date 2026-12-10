// corpus.md §5.K.147 A-held-move-guard-recursion ✅ R-FrameAlloc: a `move(…)` list's guard calls the suspending function that spawns the task: the guard runs in the task's frame, so the call is no frame-graph edge
// `hand` suspends (`ex.step`) and spawns a task whose guard hands `t` back to `hand`; the guard, like the body, runs as the task, on its own frame, so `hand` is on no frame cycle and takes no `Alloc` (R-FrameAlloc clause 5, R-Held clause 9; decision 1131; value 0, trace `ran`). (kills `src/check/index.rs` `delete match arm Some(Guard::Block(g)) in call_graph`, which counts the guard's call in the frame graph)
//~ OUTCOME value 0
//~ TRACE ran
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    linear op step() -> Unit;
}
handler Run(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    linear step() cont k { resume k(()) }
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
fn hand[ex: Exec portable migrates cross](t: Tok) -> Unit {
    ex.step();
    ex.spawn(move(t on_abort { hand[ex](t) }) || -> Unit {
        event("ran");
        discard t
    })
}
fn main[al: Alloc]() -> Int {
    with ex = Run(slots[al]()) {
        hand[ex](Tok { n: 1 })
    };
    0
}
