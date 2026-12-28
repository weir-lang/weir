// corpus.md §5.S.2 R-bound-task-aborts-by-a-canonical-handlers-clause ❌ R-Bound: the task calls the clause of `canon Go<Int>`, which was given `p` and may abort by it
//~ ERROR R-Bound @23
//~ UNCHECKED violation linear
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
effect Op { fallible op go() -> Unit; }
handler H for Op { fallible go() { abort(()) } }
effect Go<Self_> { fallible op run(__self: &Self_) -> Unit row { Op }; }
handler GoInt[q: Op] for Go<Int> { fallible run(__self: &Int) { q.go() } }
canon Go<Int> = GoInt;
fn g[c: Op](x: &Int) -> Unit { with h = canon Go<Int>[c] { h.run(x) } }
fn f[t: Tasks portable migrates cross, p: Op](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { let x = 1; g[p](&x); let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with p = H { with t = Exec(slots[al]()) { f[t, p](&out); () }; () };
    atomic_load(&out, SeqCst)
}
