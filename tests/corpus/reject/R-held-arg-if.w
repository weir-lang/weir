// corpus.md §5.S.1 R-held-arg-if ❌ R-Held, W-FnValue: a `held` argument that is an `if` choosing between two closure literals: its value is no one literal, so none is the task whose captures the perform copies
// Decision 13256: the argument must be a closure literal or a block whose value is one (R-Held clause 4); a `fn` value chosen at run time has no known summary either (W-FnValue).
//~ ERROR R-Held @36
//~ ERROR W-FnValue @36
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
    let k = true;
    with t = Exec[th](slots[al]()) {
        t.spawn(if k { || -> Unit { *r = 1 } } else { || -> Unit { *r = 2 } });
        ()
    };
    c.v *% 100 +% b.v *% 10
}
