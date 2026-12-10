// corpus.md §5.S.1 R-held-fn-value-env ❌ R-Escape: a `held` literal captures a closure-valued local whose code reads its environment (`t`), in a callee that returns before the task runs: the closure value's copy still points into the callee's frame
// Decision 13254 (found by review): native code copies the closure value, a function and a pointer to the environment its literal built in `go`'s frame, which `clob` then reuses (SIGSEGV), so a `fn` value whose code captures anything is captured by reference (R-Held clause 4). A-held-fn-value-capture is the neighbour whose closure captures nothing.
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
    t.spawn(|| -> Unit { g(); *p = 1 });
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
