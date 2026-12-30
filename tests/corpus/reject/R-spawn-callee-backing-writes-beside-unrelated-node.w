// corpus.md §5.S.1 R-spawn-callee-backing-writes-beside-unrelated-node ❌ R-Spawn: a callee allocates by an owner whose backing writes the node a capability views, and writes a node of another type of the region
// `z` alone would be apart from `y` by its type: the backing is what writes `y`, and no type of what `rw` is handed says so (R-Spawn clause 28, decision 17100).
//~ ERROR R-Spawn @49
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
handler Wr<r: region>[up: Alloc](y: Ref[r] Node) for Alloc region up shared {
    tail alloc(l: Layout) { let y = self.y; y.v = 9; up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
// --- case ---
fn rw<q: region>[f: Peek, al: Alloc](o: &mut Arena, z: Ref[q] Other) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        z.o = 2u8;
        let r = alloc_ref(*o, 1);
        ()
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(a, Other { o: 1u8 });
    with s = S(&*y) { with w = Wr[al](y) { let o = arena[w](); rw[s, al](&mut o, z) } };
    y.v
}
