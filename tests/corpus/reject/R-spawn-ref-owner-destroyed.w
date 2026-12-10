// corpus.md §5.L.7 R-spawn-ref-owner-destroyed ❌ R-Escape

// A task holds the `Ref[s]` it captures until its executor's `with` ends, and so needs `s` to own its region there; `destroy s` in the body ends it first: R-Escape where the body ends with the task still running. The region binder is found by identity after its scope has ended (decision 257). Region-liveness monitor.
//~ ERROR R-Escape @38
//~ UNCHECKED violation region-liveness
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
fn main[th: Threads, al: Alloc]() -> Int {
    let s = arena[al]();
    let r = alloc_ref(s, P { x: 1 });
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let v = r.x; if v == 1 { event("c1") } else { event("cx") } });
        destroy s;
        ()
    };
    0
}
