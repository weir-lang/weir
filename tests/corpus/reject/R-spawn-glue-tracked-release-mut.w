// corpus.md §5.S.1 R-spawn-glue-tracked-release-mut ❌ R-Spawn
// Releasing tracked arena `t` runs the glue of the `W` stored in it, which writes `x.v` through the `&mut` it holds, beside a task reading `x.v`, the executor's body having suspended on the executor: a released owner's stored values write what their `&mut`s point to, which the owner's origins hold (decision 10270). The guard of the suspension releases `t` too.
//~ ERROR R-Spawn @38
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
struct W: destruct { m: &mut Int } drop { *self.m = 5; }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = S { v: 1 };
    let t = tracked_arena[al]();
    let h = alloc_ref(t, W { m: &mut x.v });
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let z = x.v; () });
        n.yield_now() on_abort { destroy t };
        destroy t
    };
    x.v
}
