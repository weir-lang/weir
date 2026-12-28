// corpus.md §5.S.2 R-bound-task-performs-on-a-capability-inside-its-executor ❌ R-Bound: `f` starts on `t` a task that runs a boxed closure on `p`, whose `with` is inside that of `t`: `p` ends first
//~ ERROR R-Bound @36
//~ UNCHECKED violation ambient
effect Tasks {
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Op {
    tail op go() -> Unit;
}
handler H for Op {
    tail go() { () }
}
fn g1[c: Op]() -> Unit { c.go() }
fn g2[c: Op]() -> Unit { g1[c]() }
struct D: destruct { n: Int } drop[c: Op] { c.go() }
fn f[t: Tasks portable migrates cross, p: Op, al: Alloc](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { let b = dyn[al] fn[c: Op] || -> Unit { c.go() }; b[p](); destroy b; let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec(slots[al]()) { with p = H { f[t, p, al](&out); () }; () }; ();
    atomic_load(&out, SeqCst)
}
