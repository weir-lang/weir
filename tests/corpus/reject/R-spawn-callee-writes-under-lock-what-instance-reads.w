// corpus.md §5.S.1 R-spawn-callee-writes-under-lock-what-instance-reads ❌ R-Spawn: a callee writes, in the closure of a `with_lock` beside its task, the node its capability views
// A lock holds off no task that does not take it. The closure runs where it is written (R-Spawn clause 28, decision 17104).
//~ ERROR R-Spawn @41
//~ UNCHECKED violation data-race
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Loose(s: Slots[Unit, once]) for Tasks shared cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
struct Node: forget copy { v: Int }
effect Peek { tail op peek() -> Int; }
handler S(v: &Node) for Peek shared { tail peek() { (*self.v).v } }
// --- case ---
fn rw<q: region>[f: Peek, al: Alloc, l: Lock](y: Ref[q] Node, m: &Mutex[Int]) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        l.with_lock(m, |p: &mut Int| -> Unit { y.v = *p })
    }
}
fn main[al: Alloc, l: Lock]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let m = mutex(9);
    with s = S(&*y) { rw[s, al, l](y, &m) };
    y.v
}
