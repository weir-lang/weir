// corpus.md §5.S.1 R-spawn-callee-writes-through-capability ❌ R-Spawn: a callee writes by another capability beside its task, which enters one whose state views the same node
// The writer is `k`'s clause, which `rw` does not see: `enters f beside a task while writing through k` (R-Spawn clause 28).
//~ ERROR R-Spawn @42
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
effect Poke { tail op poke() -> Unit; }
handler K<r: region>(v: Ref[r] Node) for Poke { tail poke() { let v = self.v; v.v = 9 } }
fn rw[f: Peek, k: Poke, al: Alloc]() -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        k.poke()
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { with k = K(y) { rw[s, k, al]() } };
    y.v
}
