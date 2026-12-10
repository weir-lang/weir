// corpus.md §5.D.1 R-loan-owner-handed-with-borrow ❌ R-Loan, R-Migrate: a function is handed an arena whose backing writes `x` when the function destroys it, together with `&x`, which a task forked into its scope reads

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
// `f` is handed the arena, whose backing `h` holds `&mut x` and whose release runs `Wr`'s `free`, which writes `x`, together with `&x`, which reaches what that release writes, and `f` takes them for distinct storage (R-Loan clause 17, *Handing*; decision 640). Unchecked, the task's read of `x` races with the backing's write, which `f` runs after a suspension. `f` holds the arena, whose backing is the exclusive `h`, across its suspension: R-Migrate at the same call.
//~ ERROR R-Loan @74
//~ ERROR R-Migrate @74
//~ UNCHECKED violation data-race
struct Q: forget copy { x: Int }
handler Wr[up: Alloc](mut m: &mut Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(mm: Mem[_]) { *self.m = 5; up.free(mm) } tail resize(mm: &mut Mem[_], l: Layout) { up.resize(mm, l) } }
fn f[t: Tasks portable migrates cross](a: Arena, y: &Int) -> Unit {
    with s = Scope[t](t.open()) { s.fork(|| -> Unit { let z = *y; () }); t.yield_now() on_abort { destroy a }; destroy a }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let x = 1;
    with t = Exec[th](slots[al]()) {
        let r = with h = Wr[al](&mut x) {
            let a = arena[h]();
            let q = alloc_ref(a, Q { x: 1 });
            f[t](a, &x);
            0
        };
        ()
    };
    x
}
