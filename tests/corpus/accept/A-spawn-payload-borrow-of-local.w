// corpus.md §5.S.1 A-spawn-payload-borrow-of-local ✅ R-Spawn: a borrow held in a handle's payload that points at a local is not handed at the written region (value 9)
// Control of R-spawn-payload-borrow-into-written-region: `P.r` points at `main`'s `n`, and no handle into `a` the argument reaches has a payload holding an `Int` in place (`b`'s `P` holds only the borrow), so the `P` part hands nothing `rw` writes (R-Spawn clause 24, decision 14860).
//~ OUTCOME value 9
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
    let n = 1;
    let b = alloc_ref(a, P { r: &n });
    rw[th, al](&b, y);
    y.v
}
