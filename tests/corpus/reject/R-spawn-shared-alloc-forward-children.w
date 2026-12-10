// corpus.md §5.K.100 R-spawn-shared-alloc-forward-children ❌ R-Spawn: two tasks allocate through `u`, a `shared` forwarding allocator whose Δ_inst is an arena's `alloc`, so each writes the arena's allocator state beside the other
// Decision 831 (found by mutation, R-spawn-delta-inst-owner-alloc with the parent's allocation replaced by a second child): an owner's `alloc` token writes its allocator state plainly, so it is not portable, nor is `u` over it (R-ShareCap clause 2); before, `u` was portable and neither allocation through it wrote the arena's storage, so the two never met.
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
handler Up[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc]() -> Int {
    let s = arena[al]();
    with s {
        with u = Up[s.alloc] {
            with n = Exec[th](slots[al]()) {
                n.spawn(|| -> Unit { let p = alloc_raw<Int>[u](1usize); () });
                n.spawn(|| -> Unit { let p = alloc_raw<Int>[u](1usize); () });
                ()
            }
        }
    };
    destroy s;
    1
}
