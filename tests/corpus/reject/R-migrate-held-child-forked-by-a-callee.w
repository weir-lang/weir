// corpus.md §5.K.207 R-migrate-held-child-forked-by-a-callee ❌ R-Migrate: in a closure handed on, a function forks a task over its argument, which borrows out of an `Rc`
// A function that hands its argument to a task lets that go to another thread, where the executor is `cross`.
//~ ERROR R-Migrate @42
fn zap9(f: fn() -> Unit) -> Unit { f() }

effect Tasks {
    linear op join(g: &Group) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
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
struct B: forget copy { v: Int }
fn go[t: Tasks migrates cross](r: &Int) -> Int { t.spawn(|| -> Unit { let y = *r; () }); 0 }
fn main[th: Threads, al: Alloc]() -> Int {
 let c = rc[al](B { v: 1 }); zap9(|| -> Unit { with t = Exec[th](slots[al]()) { let z = go[t](&(*c).v); () }; () });
 destroy c; 0 }
