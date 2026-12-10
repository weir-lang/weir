// corpus.md §5.S.1 R-held-move-env-closure ❌ R-Escape: R-held-fn-value-env with the closure-valued local listed in the literal's `move(…)`: the moved value still points to the environment its literal built in the callee's frame
// Decision 13621 (found by review): `held_args` judged a moved capture only by what it borrows, and a closure capturing only a capability borrows nothing, so the task's record held nothing of `go`'s frame (decision 13254's hole by another route; native code does not build a moved closure yet). A moved closure whose code reads its environment is held by its local, as a copied one (R-Held clause 4).
//~ ERROR R-Escape @37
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
fn clob(n: Int) -> Int {
    let a = n *% 3 +% 1;
    let z = a *% 5 +% 77;
    let y = z +% a;
    if n == 0 { y } else { clob(n -% 1) +% y }
}
fn go[t: Tasks portable migrates cross inside(p)](p: &mut Int) -> Unit {
    let g = || -> Unit { t.yield_now() };
    t.spawn(move(g) || -> Unit { g(); *p = 1 });
    ()
}
fn main[th: Threads, al: Alloc]() -> Int {
    let c = S { v: 0 };
    let d = S { v: 0 };
    with t = Exec[th](slots[al]()) {
        go[t](&mut c.v);
        d.v = clob(50);
        ()
    };
    c.v *% 100 +% d.v
}
