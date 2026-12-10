// corpus.md §5.S.1 A-held-copy-capture-repointed ✅ R-Held: a `held` literal captures the `&mut` local `r` by its value at the hand-over, a reborrow of `c.v` (R-Held clause 4, R-Loan clause 14), so `main` may re-point `r` before the task runs: the task writes `c`
// R-spawn-repointed-parent-reads ported to a task: the original's race needs the child to see the re-point, which a by-value capture never does (decision 13250). The task writes `c` and `main` writes `b` through the re-pointed `r` beside it: value 12 on every path.
//~ OUTCOME value 12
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
struct S: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = S { v: 0 };
    let c = S { v: 0 };
    let r = &mut c.v;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { *r = 1 });
        r = &mut b.v;
        *r = 2;
        ()
    };
    c.v *% 10 +% b.v
}
