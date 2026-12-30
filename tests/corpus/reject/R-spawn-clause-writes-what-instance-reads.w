// corpus.md §5.S.1 R-spawn-clause-writes-what-instance-reads ❌ R-Spawn: a clause writes by one capability beside its task, which enters another whose state views the same node
// The handler's facts are read where it is installed, over what its `with` gives it (R-Spawn clause 28).
//~ ERROR R-Spawn @45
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
effect Go { tail op go() -> Unit; }
handler H[f: Peek, k: Poke, al: Alloc]() for Go {
    tail go() {
        with t = Loose(slots[al]()) {
            t.spawn(|| -> Unit { let n = f.peek(); () });
            t.yield_now();
            k.poke()
        }
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { with k = K(y) { with h = H[s, k, al]() { h.go() } } };
    y.v
}
