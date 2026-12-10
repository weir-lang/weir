// corpus.md §5.K.45 R-shared-owner-inside-field-writes ❌ R-Spawn: R-shared-owner-field-writes with the owner inside the handler's field (a plain struct `Hold { o: Pool }`, a struct with two owners, a generic struct `Pair<Pool>`, a type parameter `H<T>` at `T = Pool`, `Arena`, `Tracked`), allocated through by a callback handed `&` the owner, entered by two tasks of a two-worker executor
// Decision 2941 (hole). Whether a `shared` handler writes its state read the declared field type's bare owner only, so a field holding an owner inside it (a struct, or `T` instantiated to an owner) counted as not written and the token was portable; now the instantiated field type is asked whether it holds an owner. The base checker accepted every shape. Unchecked, the allocator state is written on two threads (data-race monitor).
//~ ERROR R-Spawn @69
//~ ERROR R-Spawn @70
//~ ERROR R-Spawn @79
//~ ERROR R-Spawn @80
//~ ERROR R-Spawn @89
//~ ERROR R-Spawn @90
//~ ERROR R-Spawn @99
//~ ERROR R-Spawn @100
//~ ERROR R-Spawn @109
//~ ERROR R-Spawn @110
//~ ERROR R-Spawn @119
//~ ERROR R-Spawn @120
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
struct Hold: destruct { o: Pool }
struct Two: destruct { a: Arena, p: Pool }
struct Pair<T>: destruct { t: T, n: Int }
fn fp(x: &Pool) -> Int { let g = gen_new(*x, V { x: 5 }); 0 }
fn fa(x: &Arena) -> Int { let r = alloc_ref(*x, V { x: 5 }); 0 }
fn ft(x: &Tracked) -> Int { let r = alloc_ref(*x, V { x: 5 }); 0 }
effect MkP { tail op mk(g: fn(&Pool) -> Int) -> Int; }
effect MkA { tail op mk(g: fn(&Arena) -> Int) -> Int; }
effect MkG<Self_> { tail op mk(g: fn(&Self_) -> Int) -> Int; }
handler HS(w: Hold) for MkP shared {
    tail mk(g: fn(&Pool) -> Int) { g(&self.w.o) }
    finally { let w = self.w; destroy w }
}
handler HT(w: Two) for MkA shared {
    tail mk(g: fn(&Arena) -> Int) { g(&self.w.a) }
    finally { let w = self.w; destroy w }
}
handler HP(w: Pair<Pool>) for MkP shared {
    tail mk(g: fn(&Pool) -> Int) { g(&self.w.t) }
    finally { let w = self.w; destroy w }
}
handler HG<T: destruct>(t: T) for MkG<T> shared {
    tail mk(g: fn(&T) -> Int) { g(&self.t) }
    finally { let t = self.t; destroy t }
}
fn plain_struct[th: Threads, al: Alloc]() -> Int {
    with h = HS(Hold { o: pool[al]() }) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let v = h.mk(|x: &Pool| -> Int { fp(x) }); () });
            t.spawn(|| -> Unit { let v = h.mk(|x: &Pool| -> Int { fp(x) }); () });
            ()
        }
    };
    1
}
fn two_owners[th: Threads, al: Alloc]() -> Int {
    with h = HT(Two { a: arena[al](), p: pool[al]() }) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let v = h.mk(|x: &Arena| -> Int { fa(x) }); () });
            t.spawn(|| -> Unit { let v = h.mk(|x: &Arena| -> Int { fa(x) }); () });
            ()
        }
    };
    1
}
fn generic_struct[th: Threads, al: Alloc]() -> Int {
    with h = HP(Pair<Pool> { t: pool[al](), n: 1 }) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let v = h.mk(|x: &Pool| -> Int { fp(x) }); () });
            t.spawn(|| -> Unit { let v = h.mk(|x: &Pool| -> Int { fp(x) }); () });
            ()
        }
    };
    1
}
fn param_pool[th: Threads, al: Alloc]() -> Int {
    with h = HG<Pool>(pool[al]()) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let v = h.mk(|x: &Pool| -> Int { fp(x) }); () });
            t.spawn(|| -> Unit { let v = h.mk(|x: &Pool| -> Int { fp(x) }); () });
            ()
        }
    };
    1
}
fn param_arena[th: Threads, al: Alloc]() -> Int {
    with h = HG<Arena>(arena[al]()) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let v = h.mk(|x: &Arena| -> Int { fa(x) }); () });
            t.spawn(|| -> Unit { let v = h.mk(|x: &Arena| -> Int { fa(x) }); () });
            ()
        }
    };
    1
}
fn param_tracked[th: Threads, al: Alloc]() -> Int {
    with h = HG<Tracked>(tracked_arena[al]()) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let v = h.mk(|x: &Tracked| -> Int { ft(x) }); () });
            t.spawn(|| -> Unit { let v = h.mk(|x: &Tracked| -> Int { ft(x) }); () });
            ()
        }
    };
    1
}
fn main[th: Threads, al: Alloc]() -> Int {
    plain_struct[th, al]() +% two_owners[th, al]() +% generic_struct[th, al]() +% param_pool[th, al]() +% param_arena[th, al]() +% param_tracked[th, al]()
}
