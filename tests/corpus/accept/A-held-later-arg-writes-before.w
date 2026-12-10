// corpus.md §5.S.1 A-held-later-arg-writes-before ✅ R-Held: a later argument of the perform re-points `r`, then writes `c` through a call, before the task taken at the literal exists: sequential, so nothing races
// Decision 13255: what the later argument evaluated and consumed (the call's operand `&mut c.v`) runs before the perform hands the task over, so only the children it hands over run beside the task. Value 100 on every path: the task writes 1 into `c` after `wr`'s 3.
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
fn wr(p: &mut Int) -> Unit {
    *p = 3
}
fn main[th: Threads, al: Alloc]() -> Int {
    let b = S { v: 0 };
    let c = S { v: 0 };
    let r = &mut c.v;
    with t = Exec2[th](slots[al]()) {
        t.spawn2(|| -> Unit { *r = 1 }, { r = &mut b.v; wr(&mut c.v); 0 });
        ()
    };
    c.v *% 100 +% b.v *% 10
}
