// corpus.md §5.S.1 R-spawn-generic-handler-writes-delta ❌ R-Spawn: a handler generic in `S`, installed at `Ref[a] Node`, writes a node a task reads, through a Δ_inst capability of another handler's `finally`
// `O`'s `finally` performs on `i`, a `W<Ref[a] Node>`, whose clause writes region `a` (R-Spawn clause 13, decision 16500). Unchecked: violation data-race.
//~ ERROR R-Spawn @48
//~ UNCHECKED violation data-race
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
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared {
    tail go() { with c = canon Cell<S> { c.bump(self.s) } }
}
handler O[i: Go] for Go shared {
    tail go() { () }
    finally { i.go() }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = y.v; () });
        t.yield_now();
        with i = W<Ref[a] Node>(&y) {
            with g = O[i] { g.go() }
        }
    };
    y.v
}
