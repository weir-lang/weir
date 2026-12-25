// corpus.md §5.S.1 R-spawn-generic-handler-writes-glue ❌ R-Spawn: a handler generic in `T` destroys its field in `finally`, whose glue at `W[a]` writes a node a task reads
// The handler's code sees none of the storage its `T`'s glue writes; the `with`, which fixes `T`, does (R-Spawn clause 22, decision 16504). Unchecked: violation data-race.
//~ ERROR R-Spawn @42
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
struct W: destruct { n: Ref[home] Node } drop { self.n.v = 5; }
effect Go { tail op go() -> Unit; }
handler Own<T: portable>(t: T) for Go shared {
    tail go() { () }
    finally { let o = self.t; destroy o }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let w = W { n: y };
    with t = Exec[th](slots[al]()) {
        with g = Own<W[a]>(w) {
            t.spawn(|| -> Unit { let k = y.v; () });
            t.yield_now();
            g.go()
        }
    };
    y.v
}
