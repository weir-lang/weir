// corpus.md §5.S.1 R-spawn-mut-arg-writes-behind ❌ R-Spawn
// `wr` writes `**p`, which is `x.v`, through the `&mut` that `m` holds, while a task that reads `x.v` may run, the executor's body having suspended on the executor: an `&mut` borrow handed to code that writes later writes what the `&mut`s its place holds point to, not its place alone (R-Spawn clause 13; decision 10271).
//~ ERROR R-Spawn @37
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
struct S: forget { v: Int }
fn wr(p: &mut &mut Int) -> Unit { **p = 5 }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = S { v: 1 };
    let m = &mut x.v;
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let z = x.v; () });
        n.yield_now();
        wr(&mut m)
    };
    x.v
}
