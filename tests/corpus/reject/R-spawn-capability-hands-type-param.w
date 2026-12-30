// corpus.md §5.S.1 R-spawn-capability-hands-type-param ❌ R-Spawn: two tasks each write behind the `S` a received capability's op hands them
// No local of `two` has a type naming `S`: `v` does, whose `view` may answer one value to both tasks (R-Spawn clause 25, decision 16502). Unchecked: violation data-race.
//~ ERROR R-Spawn @39
//~ ERROR R-Spawn @46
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
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 9 } }
canon Cell<Ref[_] Node> = RefCell;
effect View<S> { tail op view() -> &S; }
handler Held<S: forget portable owned>(s: &S) for View<S> shared { tail view() { self.s } }
fn two<S: forget portable owned canon(Cell)>[v: View<S> shared portable, th: Threads, al: Alloc]() -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { with c = canon Cell<S> { c.bump(v.view()) } });
        t.spawn(|| -> Unit { with c = canon Cell<S> { c.bump(v.view()) } });
        t.yield_now()
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with v = Held<Ref[a] Node>(&y) { two<Ref[a] Node>[v, th, al]() };
    y.v
}
