// corpus.md §5.K.100 R-spawn-delta-inst-owner-alloc ❌ R-Spawn: a task allocates through `u`, whose Δ_inst is an arena's `alloc`, while a second task allocates through the arena itself
// The task writes the arena's allocator state through `u`'s clause, which the `with` instantiated over `s.alloc`; the second task's `alloc_raw[s.alloc]` writes it beside the first (decision 774). Since decision 831 the hand-over is R-Spawn too: `u`'s Δ_inst, an owner's `alloc`, writes its allocator state plainly, so `u` is not portable (R-ShareCap clause 2), as R-spawn-shared-alloc-forward-children's two tasks need.
//~ ERROR R-Spawn @36
//~ ERROR R-Spawn @37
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
handler Up[up: Alloc] for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc]() -> Int {
    let s = arena[al]();
    with s {
        with u = Up[s.alloc] {
            with n = Exec[th](slots[al]()) {
                n.spawn(|| -> Unit { let p = alloc_raw<Int>[u](1usize); () });
                n.spawn(|| -> Unit { let q = alloc_raw<Int>[s.alloc](1usize); () })
            }
        }
    };
    destroy s;
    1
}
