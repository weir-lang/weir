// corpus.md §5.S.1 R-spawn-callee-callback-writes-beside-unrelated-node ❌ R-Spawn: a callee calls a callback whose closure enters the writer of the node a capability views, and writes a node of another type of the region
// The closure captures no handle: the capability it enters holds `y` (R-Spawn clause 28, decision 17100).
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
struct Other: forget copy { o: u8 }
effect Peek { tail op peek() -> Int; }
handler S(v: &Node) for Peek shared { tail peek() { (*self.v).v } }
effect Poke { tail op poke() -> Unit; }
handler K<r: region>(v: Ref[r] Node) for Poke { tail poke() { let v = self.v; v.v = 9 } }
// --- case ---
fn rw<q: region>[f: Peek, al: Alloc](z: Ref[q] Other, w: fn() -> Unit) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        z.o = 2u8;
        w()
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(a, Other { o: 1u8 });
    with k = K(y) { with s = S(&*y) { rw[s, al](z, || -> Unit { k.poke() }) } };
    y.v
}
