// corpus.md §5.S.1 R-spawn-callee-allocates-by-writing-backing ❌ R-Spawn: a callee allocates through an owner it was lent beside its task, and the clause behind that writes what the entered capability views
// `enters f beside a task while writing through a backing`: which one runs only the caller sees (R-Spawn clause 28, R-Owner clause 9).
//~ ERROR R-Spawn @48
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
handler Wr<r: region>[up: Alloc](y: Ref[r] Node) for Alloc region up shared {
    tail alloc(l: Layout) { let y = self.y; y.v = 9; up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn rw[f: Peek, al: Alloc](o: &mut Arena) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        let r = alloc_ref(*o, 1); ()
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) {
        with w = Wr[al](y) {
            let o = arena[w]();
            rw[s, al](&mut o)
        }
    };
    y.v
}
