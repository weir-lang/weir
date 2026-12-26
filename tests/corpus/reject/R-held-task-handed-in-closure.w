// corpus.md §5.K.207 R-held-task-handed-in-closure ❌ R-Escape: a closure handed on gives a function an executor, which spawns a task that owns a box of `a`; `a` is destroyed while the task waits
// The function that is given the executor hands on the task, so the closure's body is judged where the closure runs (R-Held clause 3, decision 16628).
//~ ERROR R-Escape @40
//~ UNCHECKED violation region-liveness
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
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
struct C: forget { n: Int }
fn hand[t: Tasks portable migrates cross, f: Free](b: Box[_] C) -> Unit {
    t.spawn(move(b on_abort { destroy[f] b }) || -> Unit { let k = b.n; destroy[f] b })
}
fn ap(f: fn() -> Unit) -> Unit { f() }
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with t = Exec[th](slots[al]()) {
        ap(|| -> Unit {
            with a {
                let b = new[a.alloc] C { n: 1 };
                hand[t, a.free](b)
            };
            ()
        });
        destroy[fr] a
    };
    0
}
