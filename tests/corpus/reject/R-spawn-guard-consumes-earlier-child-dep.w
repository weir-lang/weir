// corpus.md §5.K.33 R-spawn-guard-consumes-earlier-child-dep ❌ R-Escape: a guard that destroys what a running task depends on is reported where the executor's `with` ends
// (kills `src/check/edges.rs:1211:36: replace > with >= in Checker<'p>::abort_children`) The task, handed over before `Catch`'s `with` at that `with`'s level, keeps running past an abort to it, so the abort joins only tasks deeper than the `with`; the guard's `destroy b` leaves the task depending on a destroyed `b` where the executor's body ends, not at the throw.
//~ ERROR R-Escape @36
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
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let b = new[al] P { x: 1 };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let y = b.x; () });
        with c = Catch { c.throw("x") on_abort { destroy b; } };
        ()
    };
    0
}
