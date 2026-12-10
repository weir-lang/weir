// corpus.md §5.K.12 R-spawn-callback-arg ❌ R-Held, R-Bound, R-Migrate

// Decision 120: the R-Spawn failure in `run_child`'s body makes `t`'s bound `local`, which the call supplying the two-worker `Exec` does not satisfy (R-Bound): `run_child` hands its callback parameter over as it stands, `t.spawn(g)`, whose captures are unknown there. A `held` argument is a closure literal (R-Held clause 4), and `main` holds the `Rc` `c` across a call that may move it (R-Migrate). Migration monitor.
//~ ERROR R-Held @32
//~ ERROR R-Bound @33
//~ ERROR R-Migrate @33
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
fn run_child[t: Tasks](g: fn() -> Unit) -> Unit { t.spawn(g) }
fn main[th: Threads, alloc: Alloc, fr: Free]() -> Int { let c = rc[alloc](1); with t = Exec[th](slots[alloc]()) { run_child[t](|| -> Unit { let x = *c; () }) }; let v = *c; destroy c; v }
