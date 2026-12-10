// corpus.md §5.S.1 R-held-later-arg-reader ❌ R-Spawn: the held literal reads `c` through its shared copy of `r`, taken at the literal, while a task the later argument hands over writes `c`: only the later task writes
// Decision 13255: the check at the perform goes both ways, each task's writes against what the other uses; here only the later task writes. Unchecked: violation data-race.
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
    let r = &c.v;
    with t = Exec2[th](slots[al]()) {
        t.spawn2(|| -> Unit { let y = *r; () }, { let w = &mut c.v; t.spawn2(|| -> Unit { *w = 2 }, 0); r = &b.v; 0 });
        ()
    };
    c.v *% 100 +% b.v *% 10
}
