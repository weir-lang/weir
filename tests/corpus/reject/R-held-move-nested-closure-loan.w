// corpus.md §5.K.147 R-held-move-nested-closure-loan ❌ W-Move, R-Loan: a closure whose inner task's `move(…)` list names a borrow it captures depends on that borrow, so writing the borrowed place before calling it ends its loan
// `r` is named only by the inner list, yet `go` depends on it as on any name it mentions (decision 1131). No monitor: the unchecked run ends with value 0. (kills `src/check/walk.rs` `delete match arm ExprKind::Closure { moves, .. } in names_at`, which drops `r` from `go`'s names, so the call `go()` keeps no loan)
//~ ERROR W-Move @26
//~ ERROR R-Loan @29
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
fn main[al: Alloc]() -> Int {
    let b = 1;
    let r = &b;
    with ex = Drain(slots[al]()) {
        let go = || -> Unit {
            ex.spawn(move(r) || -> Unit { () })
        };
        b = 2;
        go()
    };
    0
}
