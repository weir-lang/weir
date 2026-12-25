// corpus.md §5.S.1 A-spawn-handler-task-reads-another-field ✅ R-Spawn: a clause writes behind its handler's type parameter `S` through `self.s` while tasks read `self.n: Int`, by name and through a borrow
// `self` reaches the storage behind `S` by the fields whose types name `S`: a task whose captures are none of those shares nothing the write lands on (R-Spawn clause 12, decision 16531). Neighbour: R-spawn-handler-writes-behind-state.
//~ OUTCOME value 99
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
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
handler H1<S: forget portable owned canon(Cell)>[th: Threads, al: Alloc](s: &S, n: Int) for Go shared cross {
    tail go() {
        let p = &self.n;
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let k = self.n; t.yield_now(); let j = self.n; () });
            t.spawn(|| -> Unit { let k = *p; () });
            t.yield_now();
            with c = canon Cell<S> { c.bump(self.s) };
            t.yield_now()
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H1<Ref[a] Node>[th, al](&y, 3) { g.go() };
    y.v
}
