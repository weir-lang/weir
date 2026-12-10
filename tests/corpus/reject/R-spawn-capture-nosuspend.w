// corpus.md §5.H.5 R-spawn-capture-nosuspend ❌ R-Spawn

// There is never a suspension point, but the task may run on either worker's thread.
//~ ERROR R-Spawn @30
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
fn main[th: Threads, alloc: Alloc, fr: Free]() -> Unit { let c = rc[alloc](0); with t = Exec[th](slots[alloc]()) { t.spawn(|| -> Unit { let v = *c; () }) }; destroy c; }
//| let c = Rc::new(Cell::new(0));
//| with n = nursery_on(work_stealing()) { n.spawn(|| c.set(1)); }
