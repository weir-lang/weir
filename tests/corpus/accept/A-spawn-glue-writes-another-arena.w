// corpus.md §5.S.1 A-spawn-glue-writes-another-arena ✅ R-Spawn: drop glue writes through its handle beside a task of its own, which enters a drop capability viewing another arena (value 9)
// Control of R-spawn-glue-writes-what-instance-reads.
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
struct G: destruct { r: Ref[home] Node } drop[f: Peek, al: Alloc] {
    let r = self.r;
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        r.v = 9
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(b, Node { v: 2 });
    with s = S(&*z) { let g = G { r: y }; destroy[s, al] g };
    y.v
}
