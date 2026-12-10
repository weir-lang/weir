// corpus.md §5.K.147 R-held-move-captured-local ❌ W-Move: a `move(…)` list inside a closure moves a linear local that closure captures by reference
// `go` captures `t` by reference, so neither its inner task's list nor that task's body may consume it (W-Move; decision 1131). The unchecked run calls `go` once and ends with value 0. (kills `src/check/expr.rs` `replace && with || in Checker::moved_captures`, which skips `may_consume` for a list entry in scope, so the list takes `t` and the task body consumes its own)
//~ ERROR W-Move @26
//~ ERROR W-Move @27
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
struct Tok: linear { n: Int }
fn main[al: Alloc]() -> Int {
    let t = Tok { n: 1 };
    with ex = Drain(slots[al]()) {
        let go = || -> Unit {
            ex.spawn(move(t on_abort { discard t }) || -> Unit {
                discard t
            })
        };
        go()
    };
    0
}
