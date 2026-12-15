// corpus.md §5.S.1 R-spawn-payload-borrow-into-written-region ❌ R-Spawn: a borrow held in a handle's payload that points into the region the callee writes is refused
// `rw<q>` reads `(**x).r` in a cross-thread child while writing `h`'s node. `b`'s payload `P { r: &Int }` holds no `Int` in place, but its `r` points at `y`'s node, whose `Ref[a] Node` payload holds an `Int`: the `P` part, not naming `q`, hands `a` = `q`'s instantiation (R-Spawn clauses 15, 24). Unchecked: violation data-race.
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
struct P: forget copy { r: &Int }
fn rw<q: region>[th: Threads, al: Alloc](x: &Ref[q] P, h: Ref[q] Node) -> Unit {
    let s = (**x).r;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = *s; () });
        t.yield_now();
        h.v = 9
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let b = alloc_ref(a, P { r: &(*y).v });
    rw[th, al](&b, y);
    y.v
}
