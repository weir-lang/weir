// corpus.md §5.S.1 R-held-copy-at-literal-old-write ❌ R-Loan, R-Spawn: A-held-copy-at-literal with `main` writing `c` after the hand-over: the task's copy, taken at the literal before the later argument re-points `r`, still writes `c`
// Decision 13253: the checker read the copy's origins at the perform, after the re-point, and accepted the write, which natively raced the task (base-shared). The yield lets the task run beside `main`. Unchecked: violation data-race.
//~ ERROR R-Spawn @38
//~ ERROR R-Loan @40
//~ UNCHECKED violation data-race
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
        t.yield_now();
        c.v = 5;
        ()
    };
    c.v *% 100 +% b.v *% 10
}
