// corpus.md §5.S.1 R-spawn-handler-two-type-params ❌ R-Spawn: a handler generic in `A` and `B`, whose clause reads behind one in a task and writes behind the other, installed with both at one region's handles
// The clause takes its op's `a: &A` for storage apart from what it writes behind `B` (R-Spawn clauses 15, 25, decision 16503). Unchecked: violation data-race.
//~ ERROR R-Spawn @52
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
effect See<S> { tail op see(s: &S) -> &Node; }
handler RefSee for See<Ref[_] Node> { tail see(s: &Ref[_] Node) { &**s } }
canon See<Ref[_] Node> = RefSee;
effect Two<A, B> { tail op go(a: &A, b: &B) -> Unit; }
handler Pair<A: forget portable owned canon(See), B: forget portable owned canon(Cell)>[th: Threads, al: Alloc] for Two<A, B> {
    tail go(a: &A, b: &B) {
        with s = canon See<A> {
            let p = s.see(a);
            with t = Exec[th](slots[al]()) {
                t.spawn(|| -> Unit { let k = (*p).v; () });
                t.yield_now();
                with c = canon Cell<B> { c.bump(b) }
            }
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = Pair<Ref[a] Node, Ref[a] Node>[th, al]() { g.go(&y, &y) };
    y.v
}
