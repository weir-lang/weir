// corpus.md §5.S.1 R-spawn-handler-region-beside-borrow ❌ R-Spawn: a handler holding a borrow and a handle, whose clause reads the one in a task and writes through the other, installed over one node
// The field `p: &Node` names no region, so the clause takes it for storage apart from region `r` (R-Spawn clauses 15, 25, decision 16503). Unchecked: violation data-race.
//~ ERROR R-Spawn @45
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
effect Go { tail op go() -> Unit; }
handler H<r: region>[th: Threads, al: Alloc](p: &Node, n: Ref[r] Node) for Go {
    tail go() {
        let p = self.p;
        let n = self.n;
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let k = (*p).v; () });
            t.yield_now();
            n.v = 9
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H[th, al](&*y, y) { g.go() };
    y.v
}
