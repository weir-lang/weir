// corpus.md §5.S.1 A-spawn-closure-writes-given-reads-apart ✅ R-Spawn: a closure writes through its parameter beside its task, which enters a capability of its own viewing another arena (value 9)
// Control of R-spawn-closure-writes-what-given-reads.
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
fn give<q: region>[p: Peek, al: Alloc](y: Ref[q] Node, w: fn[g: Peek portable, al: Alloc { alloc: tail } portable](Ref[q] Node) -> Unit) -> Unit { w[p, al](y) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(b, Node { v: 2 });
    with s = S(&*z) { give[s, al](y, fn[g: Peek portable, al: Alloc { alloc: tail } portable] |x: Ref[a] Node| -> Unit {
        with t = Loose(slots[al]()) {
            t.spawn(|| -> Unit { let n = g.peek(); () });
            t.yield_now();
            x.v = 9
        }
    }) };
    y.v
}
