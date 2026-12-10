// corpus.md §5.R.8 R-spawn-child-throw-outside ❌ R-Held: a task throws through a stateless `Throw` handler installed outside it
// R-Held clause 8: a task takes edges only to the handler performed on for it, its executor; an edge to another handler, here the abort `t.throw(3)` aimed past the task, is R-Held where it arises (before, R-Spawn clause 23, decision 6170, for a `NurseryOn` child). The stateless `Fail`'s token is portable (decision 6127), so the capture itself passes.
//~ ERROR R-Held @31
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
handler Fail for Throw<Int> { raise throw(e: Int) { e } }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Fail {
        with x = Exec[th](slots[al]()) { x.spawn(|| -> Unit { t.throw(3) }) };
        1
    }
}
//| use std::task::{Pool, Scope};
//| handler Fail for Throw<Int> {
//|     raise fn throw(e: Int) {
//|         e
//|     }
//| }
//| fn parse(n: Int) -> Result<Int, Int> { if n > 0 { Ok(n) } else { Err(n) } }
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     with t = Fail {
//|         with Pool(slots(), 2, atomic(false)) {
//|             with Scope(open()) {
//|                 fork(|| { let v = parse(0)?; })
//|             }
//|         };
//|         1
//|     }
//| }
