// corpus.md §5.L.5 R-shared-token-pins-resume-callee ❌ R-Bound

// Decision 280: as R-shared-token-pins-resume, the suspension on the executor in `go`, whose bound on `c` becomes one that lets `c` change threads, which `H` does not satisfy (migration monitor).
//~ ERROR R-Bound @35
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
effect Act { once op op() -> Unit; }
handler H[al: Alloc, fr: Free] for Act shared { once op() cont k { let r = rc[al](1); resume k(()); let z = *r; destroy r; event("after") } }
fn go[c: Act, t: Tasks portable migrates cross]() -> Unit { c.op(); t.yield_now() }
fn main[th: Threads, al: Alloc, fr: Free]() -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { with c = H[al, fr] { go[c, t]() } });
        ()
    }
}
