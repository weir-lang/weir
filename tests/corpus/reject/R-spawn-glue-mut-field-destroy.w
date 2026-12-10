// corpus.md §5.S.1 R-spawn-glue-mut-field-destroy ❌ R-Spawn
// `W`'s glue writes `*self.m`, which borrows `x.v`, at `destroy v` while a task that reads `x.v` may run, the executor's body having suspended on the executor: a destruction writes what its glue writes through the `&mut`s the destroyed value holds (R-Spawn clause 13). The checker compared only the region storage the drop row names with what runs beside it (decision 10270). The `&mut x.v` the body takes after the suspension writes what the task reads too.
//~ ERROR R-Spawn @37
//~ ERROR R-Spawn @38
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
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let z = x.v; () });
        n.yield_now();
        let v = W { m: &mut x.v };
        destroy v
    };
    x.v
}
