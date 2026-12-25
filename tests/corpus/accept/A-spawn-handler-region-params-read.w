// corpus.md §5.S.1 A-spawn-handler-region-params-read ✅ R-Spawn: a handler over two regions whose clause writes neither, installed with both at one arena
// Control of R-spawn-handler-region-params-alias: a `with` judges the writes its handler publishes (R-Spawn clause 25, decision 16503).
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
handler H<q: region, r: region>[th: Threads, al: Alloc](m: Ref[q] Node, n: Ref[r] Node) for Go {
    tail go() {
        let m = self.m;
        let n = self.n;
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let k = m.v; () });
            t.yield_now();
            let k = n.v; ()
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H[th, al](y, y) { g.go() };
    y.v
}
