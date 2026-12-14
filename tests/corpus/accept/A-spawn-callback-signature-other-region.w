// corpus.md §5.S.1 A-spawn-callback-signature-other-region ✅ R-Spawn: a callback whose result lies in another arena hands the writer nothing it writes (value 11)
// Control of R-spawn-callback-signature-region: `mk` returns a handle into arena `b`, so `s` is `b` here and the child reads storage `rw` does not write (R-Spawn clause 15).
//~ OUTCOME value 11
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
    let b = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(b, Node { v: 2 });
    rw[th, al](y, |h: Ref[a] Node| -> Ref[b] Node { z });
    y.v +% z.v
}
