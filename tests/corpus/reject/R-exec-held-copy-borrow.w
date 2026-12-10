// corpus.md §5.R.1 R-exec-held-copy-borrow ❌ R-Escape

// A task takes the copy `r = &g.v` by value, with what it borrows; the body destroys `g` before `finally` runs the task (decision 258). Object-liveness monitor.
//~ ERROR R-Escape @34
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("drop") }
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
    let g = G { v: 1 };
    let r = &g.v;
    with ex = Pool[th](slots[al]()) {
        ex.spawn(|| -> Unit { let v = *r; if v == 1 { event("c1") } else { event("cx") } });
        destroy g;
        ()
    };
    0
}
