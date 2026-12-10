// corpus.md §5.S.1 R-spawn-closure-body-repointed ❌ R-Spawn

// `f` writes `*r` while its task reads `b.v`, after its executor's body suspended on the executor. `f` is called after `r = &mut b.v`, so `*r` writes `b.v`: a closure's body is judged where it is written, against every owned capture its borrow may point at. Unchecked: violation data-race.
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
struct B: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let c = B { v: 0 };
    let r = &mut c.v;
    let f = || -> Unit {
        with n = Exec[th](slots[al]()) {
            n.spawn(|| -> Unit {
                let y = b.v;
                ()
            });
            n.yield_now();
            *r = 1;
            ()
        }
    };
    r = &mut b.v;
    f();
    c.v
}
