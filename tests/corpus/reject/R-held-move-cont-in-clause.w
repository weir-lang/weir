// corpus.md §5.K.147 R-held-move-cont-in-clause ❌ R-ContCapture: a clause moves its continuation into a task and resumes it in the list's guard and in the body
// Neither drive is the clause's: both are inside the task, a closure (R-ContCapture). They are not drives outside the clause's tail position either, which R-FrameAlloc would charge to `Hop`'s missing `Alloc` (clauses 6 and 8 count drives outside closures; decision 1131). No monitor watches continuation ownership: the unchecked run ends with value 1. (kills `src/check/walk.rs` `delete match arm ExprKind::Closure { body, moves, .. } in drive_positions` and `delete match arm Some(Guard::Block(g)) in drive_positions`, each adding R-FrameAlloc)
//~ ERROR R-ContCapture @24
//~ ERROR R-ContCapture @25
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
effect P { once op a() -> Unit; }
handler Hop[ex: Exec] for P {
    once a() cont k {
        ex.spawn(move(k on_abort { resume k(()) }) || -> Unit {
            resume k(())
        })
    }
}
fn main[al: Alloc]() -> Int {
    with ex = Run(slots[al]()) {
        with h = Hop[ex] { h.a(); event("after") }
    };
    1
}
