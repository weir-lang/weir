// corpus.md §5.S.1 A-spawn-generic-handler-reads ✅ R-Spawn: a handler generic in `S` whose clause and `finally` write nothing behind it, beside a reader of the node and as two tasks' token
// Control of R-spawn-generic-handler-writes-finally and R-bound-generic-handler-token: only a published write counts (R-Spawn clause 13, R-SharedState clause 9, decision 16500).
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
effect Go { tail op go() -> Unit; }
handler R<S: forget portable owned>(s: &S) for Go shared {
    tail go() { let q = self.s; () }
    finally { let q = self.s; () }
}
fn x<S: forget portable owned>[th: Threads, al: Alloc](p: &Node, s: &S) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = (*p).v; () });
        t.yield_now();
        with g = R<S>(s) { g.go() }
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
    x<Ref[a] Node>[th, al](&*y, &y);
    with g = R<Ref[a] Node>(&y) { two[g, th, al]() };
    y.v
}
