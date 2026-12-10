// corpus.md §5.S.1 A-held-copy-at-literal ✅ R-Held: a `held` literal copies its `&mut` capture `r` where it is written, so an argument after it that re-points `r` reaches no task: the task writes `c`
// Decision 13253: native code builds the literal's environment when it lowers the literal, before the later argument runs, and the checker and the interpreter copy there too (R-Held clause 4). Value 100 on every path, natively too.
//~ OUTCOME value 100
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
    let r = &mut c.v;
    with t = Exec2[th](slots[al]()) {
        t.spawn2(|| -> Unit { *r = 1 }, { r = &mut b.v; 0 });
        ()
    };
    c.v *% 100 +% b.v *% 10
}
