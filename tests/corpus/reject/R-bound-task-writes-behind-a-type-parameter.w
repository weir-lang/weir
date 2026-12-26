// corpus.md §5.K.207 R-bound-task-writes-behind-a-type-parameter ❌ R-Bound, R-Escape: a clause hands an executor it was given a task that writes behind `S`: `t: local` is asked, and what the task borrows of the state ends before it does
// The task may start on another thread, beside another of its kind (R-Spawn clauses 14 and 18). Found by an adversary of the self-hosted checker.
//~ ERROR R-Escape @37
//~ ERROR R-Bound @40
//~ UNCHECKED violation data-race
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
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Look<S> { tail op look(s: &S) -> Int; }
handler RefLook for Look<Ref[_] Node> { tail look(s: &Ref[_] Node) { (**s).v } }
canon Look<Ref[_] Node> = RefLook;
effect Go { tail op go() -> Unit; }
struct Wr<S: forget portable owned>: forget { i: S }
handler H<S: forget portable owned canon(Cell, Look)>[t: Tasks](s: &S) for Go shared { tail go() { let q = self.s; t.spawn(|| -> Unit { with c = canon Cell<S> { c.bump(q) } }) } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al](); let y = alloc_ref(a, Node { v: 1 }); let z = alloc_ref(a, Node { v: 1 }); let w = Wr<Ref[a] Node> { i: y };
    with t = Exec[th](slots[al]()) { with g = H<Ref[a] Node>[t](&y) { g.go(); g.go(); t.yield_now() } };
    y.v
}
