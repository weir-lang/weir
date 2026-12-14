// corpus.md §5.S.1 A-spawn-forwarded-type-param-value ✅ R-Spawn: a generic caller forwarding a received value of its type parameter beside the writer is judged where the parameter is instantiated (value 9)
// Control of R-spawn-made-type-param-value: `mid` receives `c: V` and forwards it to `rw`, so it hands only its own `type V`; `main` instantiates `V` with a view of `w`'s node in arena `b`, not `a`, which `rw` does not write (R-Spawn clause 15).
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
fn rw<q: region, V: forget copy portable>[th: Threads, al: Alloc](c: V, h: Ref[q] Node, g: fn(V) -> Int portable) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = g(c); () });
        t.yield_now();
        h.v = 9
    }
}
fn mid<q: region, V: forget copy portable>[th: Threads, al: Alloc](c: V, y: Ref[q] Node, g: fn(V) -> Int portable) -> Unit { rw<V>[th, al](c, y, g) }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let b = arena[al]();
    let w = alloc_ref(b, Node { v: 5 });
    mid<&Node>[th, al](&*w, y, |s: &Node| -> Int { (*s).v });
    y.v
}
