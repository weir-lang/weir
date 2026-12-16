// corpus.md §5.S.1 R-spawn-atomic-pointee-pair ❌ R-Spawn: a writer is handed `&w.a` of type `&Atomic[Int]` out of a pair that also holds a handle to a `Node` in the region written
// An atomic cell may hold its integer: a borrow of an `Atomic[Int]` may point at the `Int` in a `Node`, so the handle's region counts at that position (R-Spawn clause 15). The argument points at `w`'s own field, never into the arena; the pairing reads only types.
//~ ERROR R-Spawn @41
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
struct Two<A, B>: forget { a: A, b: B }
fn rw<q: region>[th: Threads, al: Alloc](y: Ref[q] Node, p: &Atomic[Int]) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = atomic_load(p, SeqCst); () });
        t.yield_now();
        y.v = 9
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let w = Two<Atomic[Int], Ref[a] Node> { a: atomic(3), b: y };
    rw[th, al](y, &w.a);
    y.v +% atomic_load(&w.a, SeqCst)
}
