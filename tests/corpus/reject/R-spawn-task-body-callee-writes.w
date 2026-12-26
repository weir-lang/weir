// corpus.md §5.S.2 R-spawn-task-body-callee-writes ❌ R-Spawn: what a function that a task's body calls writes behind a type parameter, by a handler it installs, the task writes
//~ ERROR R-Spawn @20
//~ UNCHECKED violation data-race
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { par[th] i in 0..2 { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } } }; slot_drop(self.s) }
}
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared { tail go() { with c = canon Cell<S> { c.bump(self.s) } } }
fn wf<S: forget portable owned canon(Cell)>(s: &S) -> Unit { with g = W<S>(s) { g.go() } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { wf<Ref[a] Node>(&y) }); t.spawn(|| -> Unit { wf<Ref[a] Node>(&y) })
    };
    y.v
}
