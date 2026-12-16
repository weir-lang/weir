// corpus.md §5.S.1 A-spawn-handle-payload-other-instance ✅ R-Spawn: an argument borrowing a `Two<Int, Int>` out of a local that also holds a handle to a `Two<Int, Bool>` in the arena the writer writes hands the child nothing it writes (value 12)
// A borrow of `Two<Int, Int>` is no place in a `Two<Int, Bool>` or a `Node`: two instances of one struct differ by their type arguments, so the handle's region is not paired with the position (R-Spawn clause 15).
//~ OUTCOME value 12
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
fn rw<q: region>[th: Threads, al: Alloc](y: Ref[q] Node, p: &Two<Int, Int>) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = (*p).a; () });
        t.yield_now();
        y.v = 9
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(a, Two<Int, Bool> { a: 2, b: true });
    let w = Two<Two<Int, Int>, Ref[a] Two<Int, Bool>> { a: Two<Int, Int> { a: 3, b: 4 }, b: z };
    rw[th, al](y, &w.a);
    y.v +% w.a.a
}
