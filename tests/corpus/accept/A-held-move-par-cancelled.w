// corpus.md §5.R.3 A-held-move-par-cancelled ✅ An executor whose `finally` cancels every task from two `par` branches: each task is cancelled before it starts, and its guard performs `ex.step`, which suspends it on the branch that cancelled it (R-Held clause 9; decision 1200; value 4, trace `guard` four times)
// Natively the cancel flag reaches the task's first step and the guard's suspension through the `with` frame's per-thread fields (`tests/native.rs` `held_move_start_guards_on_threads` runs it on threads and under TSan).
//~ OUTCOME value 4
//~ TRACE guard, guard, guard, guard
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    linear op step() -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    linear step() cont k { resume k(()) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    cancel k;
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
struct Tok: linear { n: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let i = 0;
    with ex = Pool[th](slots[al]()) {
        loop {
            if i == 4 {
                break
            } else {
                let t = Tok { n: i };
                ex.spawn(move(t on_abort { ex.step(); event("guard"); discard t }) || -> Unit {
                    event("ran");
                    discard t
                });
                i = i +% 1
            }
        }
    };
    i
}
