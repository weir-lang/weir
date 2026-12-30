// corpus.md §5.S.1 A-spawn-clause-runs-callback-before-its-write ✅ R-Spawn: a clause runs the closure its op was handed in a task, and writes a node its state holds once the executor ended (value 9)
// Control of R-spawn-clause-runs-callback-beside-its-write.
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
effect Run { tail op run(cb: fn() -> Unit within edges {} portable) -> Unit; }
handler Runs<r: region>[al: Alloc](y: Ref[r] Node) for Run {
    tail run(cb: fn() -> Unit within edges {} portable) {
        let y = self.y;
        with t = Loose(slots[al]()) {
            t.spawn(|| -> Unit { cb() });
            t.yield_now();
            ()
        };
        y.v = 9
    }
}
// --- case ---
fn rw[f: Peek portable, r: Run]() -> Unit { r.run(|| -> Unit { let n = f.peek(); () }) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { with r = Runs[al](y) { rw[s, r]() } };
    y.v
}
