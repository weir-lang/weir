// corpus.md §5.S.1 A-spawn-atomic-pointee-other-payload ✅ R-Spawn: a writer is handed `&w.a` of type `&Atomic[Int]` out of a pair that also holds a handle to a `Flags` of two `Bool`s in the region written (value 3)
// An atomic cell holds only its integer: a `Flags` holds no `Int` and no `Atomic[Int]`, so the handle's region is not paired with the position (R-Spawn clause 15).
//~ OUTCOME value 3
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
struct Flags: forget copy { on: Bool, off: Bool }
struct Two<A, B>: forget { a: A, b: B }
fn rw<q: region>[th: Threads, al: Alloc](y: Ref[q] Flags, p: &Atomic[Int]) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = atomic_load(p, SeqCst); () });
        t.yield_now();
        y.on = false
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Flags { on: true, off: false });
    let w = Two<Atomic[Int], Ref[a] Flags> { a: atomic(3), b: y };
    rw[th, al](y, &w.a);
    atomic_load(&w.a, SeqCst)
}
