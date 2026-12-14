// corpus.md §5.S.1 R-spawn-callback-signature-region ❌ R-Spawn: a region named only in a callback's signature is the region the callee writes
// `rw<q, s>(y: Ref[q] Node, mk: fn(Ref[q] Node) -> Ref[s] Node)` hands `y` to `mk` and reads the handle it returns in a cross-thread child while writing `y`; `mk = |h| h` returns `y` itself, region `a` at `s` and at `q` (R-Spawn clause 15). Unchecked: violation data-race.
//~ ERROR R-Spawn @43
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
struct Two<A, B>: forget copy { a: A, b: B }
fn rw<q: region, s: region>[th: Threads, al: Alloc](y: Ref[q] Node, mk: fn(Ref[q] Node) -> Ref[s] Node) -> Unit {
    let v = mk(y);
    let c = &*v;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = (*c).v; () });
        t.yield_now();
        y.v = 9
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    rw[th, al](y, |h: Ref[a] Node| -> Ref[a] Node { h });
    y.v
}
