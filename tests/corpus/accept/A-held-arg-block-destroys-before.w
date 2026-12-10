// corpus.md §5.S.1 A-held-arg-block-destroys-before ✅ R-Held: R-held-later-arg-destroys with the re-point, the destroy and the new box written as statements of the `held` argument's block, before its tail literal: the copy, taken at the literal, borrows `b`
// Decision 13620: the pending argument holds what the copies borrowed where the literal is evaluated, after the block's statements ran. Value 13 on every path: the task writes `b`, the new box keeps 3.
//~ OUTCOME value 13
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
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let b = S { v: 0 };
    let bx = new[al] S { v: 0 };
    let r = &mut bx.v;
    with t = Exec2[th](slots[al]()) {
        t.spawn2({ r = &mut b.v; destroy bx; bx = new[al] S { v: 3 }; || -> Unit { *r = 1 } }, 0);
        ()
    };
    let k = bx.v;
    destroy bx;
    b.v *% 10 +% k
}
