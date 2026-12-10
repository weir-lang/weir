// corpus.md §5.S.1 A-held-arg-block-repoints ✅ R-Held: a statement of the `held` argument's block re-points `r` at `b` before the tail literal: the copy, taken at the literal, sees `b` in the checker, the interpreter and native code alike
// Decision 13256: the copy is taken where the tail literal is evaluated, after the block's statements ran, so the task writes `b` and `main` may write `c`. Value 510, natively too.
//~ OUTCOME value 510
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
        t.spawn({ r = &mut b.v; || -> Unit { *r = 1 } });
        c.v = 5;
        ()
    };
    c.v *% 100 +% b.v *% 10
}
