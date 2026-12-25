// corpus.md §5.S.1 R-spawn-generic-glue-writes ❌ R-Spawn: destroying a `G<Ref[a] Node>`, whose glue writes behind `G`'s own type parameter, beside a task reading the node
// The glue is checked once, generic in `T`; what it writes behind `T` is what `T`'s argument reaches at the destruction (R-Spawn clause 22, decision 16505). Unchecked: violation data-race.
//~ ERROR R-Spawn @43
//~ ERROR R-Spawn @44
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
struct G<T: portable owned canon(Cell)>: destruct { t: T } drop {
    with c = canon Cell<T> { c.bump(&self.t) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let g = G<Ref[a] Node> { t: y };
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = y.v; () });
        t.yield_now() on_abort { destroy g };
        destroy g
    };
    y.v
}
