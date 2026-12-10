// corpus.md §5.S.1 R-spawn-glue-callee-replaces-lent ❌ R-Spawn
// `setw` replaces the `M` behind its `&mut` parameter and destroys the old value, whose glue writes `x.v` through the `&mut` it holds, beside a task that reads `x.v`, the executor's body having suspended on the executor: the callee sees its concrete type, so no destruction at a type parameter names it (decision 10271).
//~ ERROR R-Spawn @39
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
struct M: destruct { m: &mut Int } drop { *self.m = 5; }
fn setw(p: &mut M, w: M) -> Unit { let o = replace(p, w); destroy o }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = S { v: 1 };
    let y = 2;
    let v = M { m: &mut x.v };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let z = x.v; () });
        n.yield_now();
        setw(&mut v, M { m: &mut y })
    };
    destroy v;
    x.v +% y
}
