// corpus.md §5.K.45 R-shared-owner-field-writes ❌ R-Spawn, R-Par: a `shared` handler holding a region owner by value allocates through it (`gen_new(self.p, …)`, `alloc_ref(self.a, …)`), its clauses run by two tasks of an executor or two `par` branches
// Decision 2906 (hole). An allocation through an owner writes its allocator state (R-Owner clause 12), but a handler whose field holds an owner counted as not writing its state, so its token was portable; now owner fields count as written state. Shapes: a pool and an arena field entered by two tasks of a two-worker executor (R-Spawn), and a `shared cross` handler's clause and `finally` running `par` branches (R-Par). Unchecked, the allocator state is written on two threads (data-race monitor).
//~ ERROR R-Par @46
//~ ERROR R-Par @51
//~ ERROR R-Spawn @56
//~ ERROR R-Spawn @57
//~ ERROR R-Spawn @66
//~ ERROR R-Spawn @67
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
struct V: forget copy { x: Int }
effect Mk { tail op mk() -> Int; }
handler PH(p: Pool) for Mk shared {
    tail mk() { let g = gen_new(self.p, V { x: 5 }); 0 }
    finally { let p = self.p; destroy p }
}
handler AH(a: Arena) for Mk shared {
    tail mk() { let r = alloc_ref(self.a, V { x: 5 }); 0 }
    finally { let a = self.a; destroy a }
}
effect E { tail op go() -> Int; }
handler CP[th: Threads](p: Pool) for E shared cross {
    tail go() { par[th] i in 0..2 { let g = gen_new(self.p, V { x: 5 }); () }; 0 }
    finally { let p = self.p; destroy p }
}
handler CA[th: Threads](a: Arena) for E shared cross {
    tail go() { 0 }
    finally { par[th] i in 0..2 { let r = alloc_ref(self.a, V { x: 5 }); () }; let a = self.a; destroy a }
}
fn spawn_pool[th: Threads, al: Alloc]() -> Int {
    with h = PH(pool[al]()) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let v = h.mk(); () });
            t.spawn(|| -> Unit { let v = h.mk(); () });
            ()
        }
    };
    1
}
fn spawn_arena[th: Threads, al: Alloc]() -> Int {
    with h = AH(arena[al]()) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let v = h.mk(); () });
            t.spawn(|| -> Unit { let v = h.mk(); () });
            ()
        }
    };
    1
}
fn par_pool[th: Threads, al: Alloc]() -> Int { with c = CP[th](pool[al]()) { c.go() } }
fn par_arena[th: Threads, al: Alloc]() -> Int { with c = CA[th](arena[al]()) { c.go() } }
fn main[th: Threads, al: Alloc]() -> Int { spawn_pool[th, al]() +% spawn_arena[th, al]() +% par_pool[th, al]() +% par_arena[th, al]() }
