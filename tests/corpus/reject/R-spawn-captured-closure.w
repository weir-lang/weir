// corpus.md §5.K.4 R-spawn-captured-closure ❌ R-Spawn The task calls `g`, which captured non-portable `c`; captures are transitive through captured closures (R-Spawn)


//~ ERROR R-Spawn @33
//~ UNCHECKED violation migration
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
fn main[th: Threads, alloc: Alloc, fr: Free]() -> Unit {
    let c = rc[alloc](0);
    let g = || -> Unit { let v = *c; () };
    with t = Exec[th](slots[alloc]()) { t.spawn(|| -> Unit { g() }) };
    destroy c;
}
//| use std::task::{Pool};
//| fn main() with Alloc, Reactor, Sys, Threads {
//|     let c = rc(0);
//|     let g = || { let v = *c; () };
//|     with Pool(slots(), 2, atomic(false)) { spawn(|| { g() }) }
//| }
