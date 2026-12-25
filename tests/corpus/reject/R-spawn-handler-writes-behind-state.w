// corpus.md §5.S.1 R-spawn-handler-writes-behind-state ❌ R-Spawn: two tasks a clause forks write behind its handler's type parameter `S` through the field `s: &S`
// R-par-handler-writes-behind-state with tasks: each closure writes what its siblings and the clause reach through `self` (R-Spawn clause 12, decision 16530). Unchecked: violation data-race.
//~ ERROR R-Spawn @35
//~ ERROR R-Spawn @36
//~ UNCHECKED violation data-race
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
handler H1<S: forget portable owned canon(Cell)>[th: Threads, al: Alloc](s: &S) for Go shared cross { tail go() { 
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { with c = canon Cell<S> { c.bump(self.s) } });
        t.spawn(|| -> Unit { with c = canon Cell<S> { c.bump(self.s) } });
        t.yield_now()
    }
 } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H1<Ref[a] Node>[th, al](&y) { g.go() };
    y.v
}
