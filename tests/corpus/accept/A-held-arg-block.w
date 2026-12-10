// corpus.md §5.S.1 A-held-arg-block ✅ R-Held: a `held` argument that is a block running code (a closure `g`, called) before the closure literal it ends in: the tail literal is the task, its `copy` captures copied where it is evaluated
// Decision 13256 (verdict change, R-Held × the metamorphic dead-`let` law): decision 13252 refused this block, since native code copied the captures of the first literal it lowered inside the argument, `g`; native code now copies those of the literal the argument's value is, as the checker and the interpreter do. The task writes `c` through its copy of `r`, `main` writes `b`: value 120, natively too.
//~ OUTCOME value 120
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
        t.spawn({ let g = || -> Unit { () }; g(); || -> Unit { *r = 1 } });
        r = &mut b.v;
        *r = 2;
        ()
    };
    c.v *% 100 +% b.v *% 10
}
