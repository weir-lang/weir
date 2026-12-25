// corpus.md §5.S.1 A-spawn-finally-performs-generic-handler ✅ R-Spawn: R-spawn-finally-performs-generic-handler with the capability's handler at `Int`
// Control: an `Int` reaches no storage, so the perform in `finally` writes none (R-Spawn clause 13, decision 16507).
//~ OUTCOME value 1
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
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 9 } }
canon Cell<Ref[_] Node> = RefCell;
handler IntCell for Cell<Int> { tail bump(s: &Int) { () } }
canon Cell<Int> = IntCell;
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared { tail go() { with c = canon Cell<S> { c.bump(self.s) } } }
handler O[i: Go] for Go shared { tail go() { () } finally { i.go() } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let n = 3;
    with t = Exec[th](slots[al]()) {
        with i = W<Int>(&n) {
            with g = O[i] {
                t.spawn(|| -> Unit { let k = y.v; () });
                t.yield_now()
            }
        }
    };
    y.v
}
