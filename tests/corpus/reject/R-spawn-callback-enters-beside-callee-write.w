// corpus.md §5.S.1 R-spawn-callback-enters-beside-callee-write ❌ R-Spawn: a closure entering a capability is handed to a callee that runs it in a task beside its own write
// `run` says `calls cb beside a task while writing q`, so `rw`, whose closure enters `f`, says `enters f` so (R-Spawn clause 28, decision 17100).
//~ ERROR R-Spawn @43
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
fn run<q: region>[al: Alloc](y: Ref[q] Node, cb: fn() -> Unit portable) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { cb() });
        t.yield_now();
        y.v = 9
    }
}
fn rw<q: region>[f: Peek, al: Alloc](y: Ref[q] Node) -> Unit {
    run[al](y, || -> Unit { let n = f.peek(); () })
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, al](y) };
    y.v
}
