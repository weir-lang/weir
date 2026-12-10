// corpus.md §5.S.1 R-held-later-arg-task ❌ R-Spawn: a later argument of the perform hands over a task writing `c` through `r` before it re-points `r`: the held literal's copy, taken at the literal, writes `c` beside it
// Decision 13255 (found by review): the literal's copy was checked against the children pending at the literal, and the later argument's child against the pending argument, never the two tasks against each other. The yield lets the tasks run beside `main`. Unchecked: violation data-race.
//~ ERROR R-Spawn @35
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
        t.spawn2(|| -> Unit { *r = 1 }, { t.spawn2(|| -> Unit { *r = 2 }, 0); r = &mut b.v; 0 });
        t.yield_now();
        b.v = 5;
        ()
    };
    c.v *% 100 +% b.v *% 10
}
