// corpus.md §5.S.1 R-spawn-callee-loop-writes-next-turn ❌ R-Spawn: a callee writes a node at the start of each turn of a loop that ends by starting a task entering a capability viewing it
// The task of one turn may still run in the next (R-Spawn clause 28).
//~ ERROR R-Spawn @48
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
fn rw<q: region>[f: Peek, al: Alloc](y: Ref[q] Node) -> Unit {
    with t = Loose(slots[al]()) {
        let i = 0;
        loop {
            if i < 2 {
                y.v = i;
                t.spawn(|| -> Unit { let n = f.peek(); () });
                t.yield_now();
                i = i +% 1
            } else {
                break
            }
        }
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, al](y) };
    y.v
}
