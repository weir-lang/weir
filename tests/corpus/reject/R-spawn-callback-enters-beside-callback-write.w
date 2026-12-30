// corpus.md §5.S.1 R-spawn-callback-enters-beside-callback-write ❌ R-Spawn: of two closures handed to a callee, one enters a capability in its task and the other writes what that views
// `run` says `calls cb beside a task while writing by a call of w` (R-Spawn clause 28, decision 17100).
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
fn run[al: Alloc](w: fn() -> Unit, cb: fn() -> Unit portable) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { cb() });
        t.yield_now();
        w()
    }
}
fn rw<q: region>[f: Peek, al: Alloc](y: Ref[q] Node) -> Unit {
    run[al](|| -> Unit { y.v = 9 }, || -> Unit { let n = f.peek(); () })
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, al](y) };
    y.v
}
