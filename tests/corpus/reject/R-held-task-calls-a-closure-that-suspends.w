// corpus.md §5.S.2 R-held-task-calls-a-closure-that-suspends ❌ R-Held: the task calls `k` by its name, and `k` suspends on `q`, which is not the executor that the task runs in
//~ ERROR R-Held @32
//~ UNCHECKED violation linear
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
    once op go() -> Unit;
}
handler H for Op {
    once go() cont k { cancel k }
}
fn g1[c: Op]() -> Unit { c.go() }
fn g2[c: Op]() -> Unit { g1[c]() }
struct D: destruct { n: Int } drop[c: Op] { c.go() }
fn f[al: Alloc](out: &Atomic[Int]) -> Unit {
    with q = H { with t = Exec(slots[al]()) { t.spawn(|| -> Unit { let k = || -> Unit { q.go() }; k(); let o = fetch_add(out, 1, SeqCst); () }); () }; () }
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    f[al](&out); ();
    atomic_load(&out, SeqCst)
}
