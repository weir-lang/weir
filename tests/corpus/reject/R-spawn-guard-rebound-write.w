// corpus.md §5.L.7 R-spawn-guard-rebound-write ❌ R-Spawn
// The guarded expression re-points `m` from `j.v` to `i.v`, which the task it handed over (outside its blocks) reads; the guard writes `*m`, checked where `m` still pointed to `j.v`, so on the abort path it writes `i.v` while the task runs (decision 706), the executor's body having suspended on the executor.
//~ ERROR R-Spawn @40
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
    let i = I { v: 0 };
    let j = I { v: 0 };
    let k = 0;
    let m = &mut j.v;
    with n = Exec[th](slots[al]()) {
        n.yield_now();
        with c = Catch {
            both({ m = &mut i.v; () }, both(n.spawn(|| -> Unit { let y = i.v; () }), c.throw("x"))) on_abort { *m = 5; }
        }
    };
    i.v +% j.v +% k
}
