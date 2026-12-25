// corpus.md §5.S.1 A-spawn-generic-handler-scalar ✅ R-Spawn: a handler generic in `S`, whose clause and `finally` run code at `S`, beside a reader and as two tasks' token, at `Int`
// Control of R-spawn-generic-handler-writes-clause and R-bound-generic-handler-token: an `Int` reaches no storage (R-Spawn clause 13, decision 16500).
//~ OUTCOME value 1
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
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 9 } }
canon Cell<Ref[_] Node> = RefCell;
handler IntCell for Cell<Int> { tail bump(s: &Int) { () } }
canon Cell<Int> = IntCell;
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared {
    tail go() { with c = canon Cell<S> { c.bump(self.s) } }
    finally { with c = canon Cell<S> { c.bump(self.s) } }
}
fn x<S: forget portable owned canon(Cell)>[th: Threads, al: Alloc](p: &Node, s: &S) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = (*p).v; () });
        t.yield_now();
        with g = W<S>(s) { g.go() }
    }
}
fn two[g: Go shared portable, th: Threads, al: Alloc]() -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { g.go() });
        t.spawn(|| -> Unit { g.go() });
        t.yield_now()
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let n = 3;
    x<Int>[th, al](&*y, &n);
    with g = W<Int>(&n) { two[g, th, al]() };
    y.v
}
