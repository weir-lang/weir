// corpus.md §5.K.100 R-bound-owner-alloc-param-children ❌ R-Bound: `f`'s two forked tasks allocate through its capability parameter `t`, so `t` must be portable, and `main` supplies an arena's `alloc`, whose every allocation writes the arena's allocator state

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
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
            if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
                cancel k
            } else if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
// Decision 831: the capability-parameter route of R-spawn-shared-alloc-forward-children. `f` sees no owner, so only the token's portability (R-ShareCap clause 2) can keep the arena's allocator off two workers at once; before, an owner's `alloc` token was portable. Unchecked: `data-race`.
//~ ERROR R-Bound @71
//~ UNCHECKED violation data-race
fn f<r: region>[t: Alloc[r], x: Tasks portable migrates cross]() -> Unit {
    with s = Scope[x](x.open()) {
        s.fork(|| -> Unit { let p = alloc_raw<Int>[t](1usize); () });
        s.fork(|| -> Unit { let p = alloc_raw<Int>[t](1usize); () });
        ()
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let s = arena[al]();
    with x = Exec[th](slots[al]()) { with s { f[s.alloc, x]() } };
    destroy s;
    1
}
