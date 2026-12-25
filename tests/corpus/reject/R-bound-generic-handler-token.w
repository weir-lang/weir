// corpus.md §5.S.1 R-bound-generic-handler-token ❌ R-Bound: a handler generic in `S` whose clause writes behind its state's `S` has no portable token at `S = Ref[a] Node`
// `two` hands the token to two tasks, which write one node through it (R-SharedState clause 9, decision 16501). Unchecked: violation data-race.
//~ ERROR R-Bound @47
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
    with g = W<Ref[a] Node>(&y) { two[g, th, al]() };
    y.v
}
