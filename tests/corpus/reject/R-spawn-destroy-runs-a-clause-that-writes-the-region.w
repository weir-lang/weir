// corpus.md §5.S.1 R-spawn-destroy-runs-a-clause-that-writes-the-region ❌ R-Spawn: a value's storage is given back by an allocator whose `free` writes the arena that a spawned task reads
// The allocation runs `alloc`, which writes there too: each is a race.
//~ ERROR R-Spawn @28
//~ ERROR R-Spawn @29
//~ UNCHECKED violation data-race
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } } };
        slot_drop(self.s)
    }
}
struct Node: forget copy { v: Int }
handler U<q: region>[up: Alloc](mut r: Ref[q] Node) for Alloc region up {
    tail alloc(l: Layout) { self.r.v = 7; up.alloc(l) }
    tail free(m: Mem[_]) { self.r.v = 7; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let x = r.v; () });
        n.yield_now();
        with u = U[al](r) {
            let b = new[u] Node { v: 1 };
            destroy[u] b
        }
    };
    r.v
}
