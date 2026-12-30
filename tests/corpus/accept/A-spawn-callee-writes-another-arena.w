// corpus.md §5.S.1 A-spawn-callee-writes-another-arena ✅ R-Spawn: a callee writes a node beside its task, which enters a capability viewing a node of another arena (value 9)
// Control of R-spawn-callee-writes-what-instance-reads: the regions differ (R-Spawn clause 28).
//~ OUTCOME value 9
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
fn rw<q: region>[f: Peek, al: Alloc](y: Ref[q] Node) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        y.v = 9
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(b, Node { v: 2 });
    with s = S(&*z) { rw[s, al](y) };
    y.v
}
