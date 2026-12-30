// corpus.md §5.S.1 R-spawn-closure-writes-what-given-reads ❌ R-Spawn: a closure writes through its parameter beside its task, which enters a capability of its own that its caller gives it a view of the same node for
// What `g` is only the call of `give` sees, which supplies `s` for `p` (R-Spawn clause 28).
//~ ERROR R-Spawn @34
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
fn give<q: region>[p: Peek, al: Alloc](y: Ref[q] Node, w: fn[g: Peek portable, al: Alloc { alloc: tail } portable](Ref[q] Node) -> Unit) -> Unit { w[p, al](y) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { give[s, al](y, fn[g: Peek portable, al: Alloc { alloc: tail } portable] |x: Ref[a] Node| -> Unit {
        with t = Loose(slots[al]()) {
            t.spawn(|| -> Unit { let n = g.peek(); () });
            t.yield_now();
            x.v = 9
        }
    }) };
    y.v
}
