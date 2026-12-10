// corpus.md §5.S.1 R-held-later-arg-callee ❌ R-Spawn: R-held-later-arg-task with the later argument's task handed over by a callee given `r`, both tasks incrementing `c` in a loop
// Decision 13255 (found by review): the base accepted it, its interpreter copying `r` at the perform, after the re-point, while native code copied at the literal and raced (lost updates, ThreadSanitizer). Unchecked: violation data-race.
//~ ERROR R-Spawn @38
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
fn go2[t: T2 portable migrates cross inside(p)](p: &mut Int) -> Unit {
    t.spawn2(|| -> Unit { let i = 0; loop { if i == 2 { break } else { *p = *p +% 1; i = i +% 1 } } }, 0)
}
fn main[th: Threads, al: Alloc]() -> Int {
    let b = S { v: 0 };
    let c = S { v: 0 };
    let r = &mut c.v;
    with t = Exec2[th](slots[al]()) {
        t.spawn2(|| -> Unit { let i = 0; loop { if i == 2 { break } else { *r = *r +% 1; i = i +% 1 } } }, { go2[t](r); r = &mut b.v; 0 });
        ()
    };
    c.v
}
