// corpus.md §5.L.7 R-spawn-ref-owner-moved ❌ R-Escape

// A task captures a `Ref[s]` and the executor's body moves `s` into a callee that destroys it before the `with` ends, which bounds the task: R-Escape where the body ends (decision 257). Region-liveness monitor.
//~ ERROR R-Escape @39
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
fn sink(a: Arena) -> Unit { destroy a }
fn main[th: Threads, al: Alloc]() -> Int {
    let s = arena[al]();
    let r = alloc_ref(s, P { x: 1 });
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let v = r.x; if v == 1 { event("c1") } else { event("cx") } });
        sink(s);
        ()
    };
    0
}
