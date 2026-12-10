// corpus.md §5.R.1 R-exec-held-ref-region ❌ R-Escape

// A task takes the copy `r: Ref[s] P` by value, so it needs `s` to own its region until `finally` runs it; the body destroys `s` first (decision 258). Region-liveness monitor.
//~ ERROR R-Escape @34
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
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
fn main[al: Alloc, th: Threads]() -> Int {
    let s = arena[al]();
    let r = alloc_ref(s, P { x: 1 });
    with ex = Pool[th](slots[al]()) {
        ex.spawn(|| -> Unit { let v = r.x; if v == 1 { event("c1") } else { event("cx") } });
        destroy s;
        ()
    };
    0
}
