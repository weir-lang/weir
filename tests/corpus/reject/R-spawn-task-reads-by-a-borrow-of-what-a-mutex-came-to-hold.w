// corpus.md §5.K.17 R-spawn-task-reads-by-a-borrow-of-what-a-mutex-came-to-hold ❌ R-Spawn: a task names a borrow of a mutex that came to hold a borrow of the node which the parent writes (R-Spawn clause 1)
//~ ERROR R-Spawn @34
//~ UNCHECKED violation data-race
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) } tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { break } } };
        slot_drop(self.s)
    }
}
struct Node: forget copy { v: Int }
fn mk(r: &Node) -> Mutex[&Node] { mutex(r) }
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let y = alloc_ref(a, Node { v: 2 });
    let z = alloc_ref(b, Node { v: 2 });
    let m = mk(&*z);
    with t = Exec[th](slots[al]()) {
        l.with_lock(&m, |p: &mut &Node| -> Unit { *p = &*y });
        let z_w = &m;
        t.spawn(|| -> Unit {
            let k = l.with_lock(& *z_w, |c: &mut &Node| -> Int { (**c).v });
            ()
        });
        t.yield_now();
        y.v = 9
    };
    y.v
}
