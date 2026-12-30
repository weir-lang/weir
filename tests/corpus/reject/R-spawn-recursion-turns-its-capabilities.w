// corpus.md §5.S.1 R-spawn-recursion-turns-its-capabilities ❌ R-Spawn: a function that turns its seven capabilities by one at each call enters the first in a task beside its write, and the last views what it writes
// Each call says one capability more of `rec`, so what it says is whole after seven (R-Spawn clause 28, decision 17103).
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
fn rec<q: region>[f: Peek, g: Peek, h: Peek, i: Peek, j: Peek, k: Peek, l: Peek, al: Alloc](y: Ref[q] Node, n: Int) -> Unit {
    if n == 0 {
        with t = Loose(slots[al]()) {
            t.spawn(|| -> Unit { let m = f.peek(); () });
            t.yield_now();
            y.v = 9
        }
    } else {
        rec[g, h, i, j, k, l, f, al](y, n -% 1)
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let n = Node { v: 3 };
    with o = S(&n) { with s = S(&*y) { rec[o, o, o, o, o, o, s, al](y, 6) } };
    y.v
}
