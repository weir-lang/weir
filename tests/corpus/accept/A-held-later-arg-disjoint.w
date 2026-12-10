// corpus.md §5.S.1 A-held-later-arg-disjoint ✅ R-Held: the later argument of a perform runs an executor of its own to its end, its task writing `c` through `r`, then hands over a task writing `d`: neither runs beside the held literal's copy, writing `c`, in a way that shares storage
// Decision 13255: of the children the later argument made, only one still pending at the perform runs beside the task (`u`'s task ended with its `with`), and only storage both reach conflicts (the task writing `d`). Value 103, natively too.
//~ OUTCOME value 103
// --- shared setup ---
effect T2 {
    once op yield_now() -> Unit;
    tail op spawn2(f: held fn() -> Unit, x: Int) -> Unit;
}
handler Exec2[th: Threads](s: Slots[Unit, once]) for T2 shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn2(f: fn() -> Unit, x: Int) { slot_push_ready(self.s, task(f)) }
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
struct S: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = S { v: 0 };
    let c = S { v: 0 };
    let d = S { v: 0 };
    let r = &mut c.v;
    let q = &mut d.v;
    with t = Exec2[th](slots[al]()) {
        t.spawn2(|| -> Unit { *r = 1 }, {
            with u = Exec2[th](slots[al]()) { u.spawn2(|| -> Unit { *r = 2 }, 0) };
            t.spawn2(|| -> Unit { *q = 3 }, 0);
            r = &mut b.v;
            0
        });
        ()
    };
    c.v *% 100 +% b.v *% 10 +% d.v
}
