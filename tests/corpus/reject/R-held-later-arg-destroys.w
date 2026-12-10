// corpus.md §5.S.1 R-held-later-arg-destroys ❌ R-Escape: a later argument of the perform re-points `r`, destroys the box the held literal's copy of `r` borrows and allocates another in its place: the task writes freed storage
// Decision 13620 (found by review): from the literal to the perform only the pending argument held what the copy borrows, and it held the local `r`, which the later argument re-points. The pending argument now also holds the storage the copies borrowed at the literal, not their loans (A-held-later-arg-writes-before), so a later argument may not destroy or move it. Unchecked: violation object-liveness.
//~ ERROR R-Escape @35
//~ UNCHECKED violation object-liveness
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
        t.spawn2(|| -> Unit { *r = 1 }, { r = &mut b.v; destroy bx; bx = new[al] S { v: 3 }; 0 });
        ()
    };
    let k = bx.v;
    destroy bx;
    b.v *% 10 +% k
}
