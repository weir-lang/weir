// corpus.md §5.S.1 A-spawn-generic-glue-scalar ✅ R-Spawn: destroying a `G<Int>`, whose glue writes behind `G`'s own type parameter, beside a task reading a node
// Control of R-spawn-generic-glue-writes: an `Int` reaches no storage (R-Spawn clause 22, decision 16505).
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
struct G<T: portable owned canon(Cell)>: destruct { t: T } drop {
    with c = canon Cell<T> { c.bump(&self.t) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let g = G<Int> { t: 3 };
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = y.v; () });
        t.yield_now() on_abort { destroy g };
        destroy g
    };
    y.v
}
