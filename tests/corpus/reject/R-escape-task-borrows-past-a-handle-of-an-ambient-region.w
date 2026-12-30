// corpus.md §5.K.17 R-escape-task-borrows-past-a-handle-of-an-ambient-region ❌ R-Escape: a function spawns a task that borrows past a handle of the region its `Alloc` serves: no caller is told (decision 16993)
//~ ERROR R-Escape @31
//~ UNCHECKED violation data-race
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
    tail open() { slot_group(self.s) } tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) } linear join(g: &Group) cont k { slot_group_join(self.s, g, k) } tail close(g: Group) { slot_group_close(self.s, g) } tail waker() { slot_new(self.s) } once park(w: Waker) cont k { slot_park(self.s, w, k) } tail wake(w: Waker) { () } once yield_now() cont k { slot_push_ready(self.s, k) } tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { break } } };
        slot_drop(self.s)
    }
}
struct Node: forget copy { v: Int }
struct C: forget { n: Int }
fn hand[t: Tasks portable migrates cross, al: Alloc](y: Ref[_] Node) -> Unit {
    let z = new[al] C { n: 0 };
    forget z;
    let z_w = &* y;
    t.spawn(|| -> Unit {
        let k = z_w.v;
    })
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        with a { hand[t, a.alloc](r) };
        t.yield_now();
        r.v = 2
    };
    destroy[fr] a;
    0
}
