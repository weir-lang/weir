// corpus.md §5.S.1 R-spawn-handler-region-params-alias ❌ R-Spawn: a handler over two regions whose clause reads one in a task and writes the other, installed with both at one arena
// R-region-write-region-params-alias at a `with`, whose handler publishes its write of `r` as a callee does (R-Spawn clauses 15, 25, decision 16503). Unchecked: violation data-race.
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
handler H<q: region, r: region>[th: Threads, al: Alloc](m: Ref[q] Node, n: Ref[r] Node) for Go {
    tail go() {
        let m = self.m;
        let n = self.n;
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let k = m.v; () });
            t.yield_now();
            n.v = 9
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H[th, al](y, y) { g.go() };
    y.v
}
