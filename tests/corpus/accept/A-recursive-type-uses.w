// corpus.md §5.M.5 A-recursive-type-uses ✅ Recursive struct types through `Rc`, `Ref[home]` and `Box[home]`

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
// every type query (needs-drop, borrows, exclusive borrows, portability,
// continuations, drop row) terminates. The values come from functions
// that always throw, so only the checker sees them (unwind "none").
// Vehicle: the portability query is a forked task's capture of `r` (was a `NurseryOn` child; the `Spawn` stack is gone).
//~ OUTCOME unwind "none"
struct L: destruct { x: Int, next: Rc[heap] L }
struct M: forget { x: Int, next: Ref[home] M }
struct B: forget { x: Int, next: Box[home] B }
struct D: destruct { x: Int, next: Box[home] D } drop { event("d") }
fn md[t: Throw]() -> D { t.throw("none") }
fn mk[t: Throw]() -> L { t.throw("none") }
fn mm[t: Throw]() -> M[_] { t.throw("none") }
fn mb[t: Throw]() -> B { t.throw("none") }
effect Get { tail op get(l: L) -> L; }
handler H(m: M[_]) for Get { tail get(l: L) { l } }
fn use_l[fr: Free[heap]](l: L) -> Int { let x = l.x; destroy l; x }
fn main[t: Throw, fr: Free[heap], al: Alloc, th: Threads]() -> Int {
    let m = mm[t]();
    let b = mb[t]();
    forget b;
    let r = &m;
    let c = || -> Int { r.x };
    with ex = Exec[th](slots[al]()) {
        with s = Scope[ex](ex.open()) { s.fork(|| -> Unit { let y = r.x; () }); () };
        ()
    };
    let h = mm[t]();
    let l = mk[t]();
    let n = with g = H(h) { use_l[fr](g.get(l)) };
    let d = md[t]();
    destroy d;
    n +% c()
}
