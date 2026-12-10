// corpus.md §5.S.1 R-spawn-glue-cap-clause-write ❌ R-Spawn
// `W`'s glue performs `c.set(5)`, whose clause writes `self.h.v` in region `a` through the `Ref` its state holds, at `destroy v` beside a task reading `r.v`, the executor's body having suspended on the executor: the capabilities a destruction supplies its glue run their clauses there, as at a perform (decision 10270). The perform written directly is refused the same way.
//~ ERROR R-Spawn @41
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
struct Node: forget copy { v: Int }
effect Set { tail op set(v: Int) -> Unit; }
handler Cell<r: region>(mut h: Ref[r] Node) for Set { tail set(v: Int) { self.h.v = v } }
struct W: destruct { k: Int } drop[c: Set] { c.set(5) }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let z = r.v; () });
        n.yield_now();
        with c = Cell(r) {
            let v = W { k: 1 };
            destroy v
        }
    };
    r.v
}
