// corpus.md §5.S.1 A-spawn-capability-shared-param-other ✅ R-Spawn: a supplied capability's state views the node the callee writes, but its op only takes a `&Node` and returns an `Int`: it hands the callee nothing it writes (value 13)
// A shared borrow an op takes is no position through which its clause hands the callee a value: the clause cannot write through it (R-Spawn clause 15).
//~ OUTCOME value 13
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
effect Peek { tail op peek(o: &Node) -> Int; }
handler S(v: &Node) for Peek shared {
    tail peek(o: &Node) { (*o).v +% (*self.v).v }
}
fn rw<q: region>[f: Peek, th: Threads, al: Alloc](y: Ref[q] Node) -> Int {
    let m = Node { v: 3 };
    let n = f.peek(&m);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = m.v; () });
        t.yield_now();
        y.v = 9
    };
    n
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let n = with s = S(&*y) { rw[s, th, al](y) };
    y.v +% n
}
