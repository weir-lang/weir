// corpus.md §5.K.100 R-spawn-owner-backing-writes ❌ R-Spawn, R-Migrate: an arena's first allocation refills from its backing `u`, whose `alloc` clause writes the node a task reads
// An allocation through an owner writes what its backings' clauses write (`owner_puts`), through its `alloc` capability (`new[s.alloc]`) or the owner itself (`alloc_ref(s, …)`) alike (decision 774). The executor's body suspends on the executor first, so the allocations run beside the task; the exclusive `u` the body goes on using after that suspension is R-Migrate there.
//~ ERROR R-Spawn @45
//~ ERROR R-Spawn @46
//~ ERROR R-Migrate @44
//~ UNCHECKED violation data-race
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
struct Node: forget copy { v: Int }
handler U<q: region>[up: Alloc](mut r: Ref[q] Node) for Alloc region up {
    tail alloc(l: Layout) { self.r.v = 7; up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with u = U[al](r) {
        let s = arena[u]();
        with n = Exec[th](slots[al]()) {
            n.spawn(|| -> Unit { let x = r.v; () });
            n.yield_now();
            with s { let y = new[s.alloc] Node { v: 3 }; destroy[] y };
            let z = alloc_ref(s, 5);
            ()
        };
        destroy s
    };
    r.v
}
