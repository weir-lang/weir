// corpus.md §5.K.17 R-migrate-task-by-an-executor-of-an-open-bound ❌ R-Migrate: a function gives its argument to a task by an executor whose bound says neither `local` nor `cross`, and it is supplied a `cross` one: the argument may not borrow out of an `Rc` (R-Migrate clause 5, decision 17128; found by the fuzzer)
//~ ERROR R-Migrate @29
//~ UNCHECKED violation migration
effect Tasks {
    linear op join(g: &Group) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) } tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { break } } };
        slot_drop(self.s)
    }
}
struct B: forget copy { v: Int }
fn go[t: Tasks](r: &Int) -> Int {
    t.spawn(|| -> Unit {
        let y = *r;
        ()
    });
    0
}
fn main[th: Threads, al: Alloc]() -> Int {
    let c = rc[al](B { v: 1 });
    with t = Exec[th](slots[al]()) {
        let z = go[t](&(*c).v);
        ()
    };
    destroy c;
    0
}
