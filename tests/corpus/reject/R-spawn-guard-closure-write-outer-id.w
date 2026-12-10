// corpus.md §5.K.33 R-spawn-guard-closure-write-outer-id ❌ R-Spawn: as R-spawn-guard-later-abort-write, with the guard's write made by a closure it creates and a block local declared before the written capture
// (kills `check_closure`'s `targets` deletion: the guard log kept the closure's own number for `i`, and a closure numbers only the locals in scope, so with `z` out of scope that number names another local of `main`, and the task's read of `i` no longer met the write) The task reads `i.v`; the guard's closure writes it while the task runs.
//~ ERROR R-Spawn @41
//~ ERROR R-Spawn @42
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
struct I: forget { v: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn both(a: Unit, b: Unit) -> Unit { () }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = { let z = 3; z };
    let b = 4;
    let i = I { v: 0 };
    with n = Exec[th](slots[al]()) {
        n.yield_now();
        with c = Catch {
            both(n.spawn(|| -> Unit { let y = i.v; () }), c.throw("x")) on_abort {
                let w = || -> Unit { i.v = 1; };
                w();
            }
        }
    };
    i.v +% a +% b
}
