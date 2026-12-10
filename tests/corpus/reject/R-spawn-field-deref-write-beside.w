// corpus.md §5.S.1 R-spawn-field-deref-write-beside ❌ R-Spawn

// `*s.r = 1` writes `b.v` through the `&mut` that `s`'s field holds while the task reads `b.v`, the executor's body having suspended on the executor so that the second worker runs it beside the task. The write was taken to land on `s`, its root, as a write through a field with no dereference does, so it was not compared with what the task captures (hole, found checking decision 1100's routes; decision 1101). Unchecked: violation data-race.
//~ ERROR R-Spawn @41
//~ UNCHECKED violation data-race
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
struct B: forget { v: Int }
struct P: forget { r: &mut Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let s = P { r: &mut b.v };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit {
            let y = b.v;
            ()
        });
        n.yield_now();
        *s.r = 1;
        ()
    };
    b.v
}
