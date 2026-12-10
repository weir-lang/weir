// corpus.md §5.L.4 R-tracked-child-glue-borrow ❌ W-ClosureBorrow, R-Spawn
// As R-tracked-glue-borrow with the `alloc_ref` in a task: `t` is the task's capture, so the dependency on `g` that releasing `t` needs is a store into storage the task does not own (decision 298; found by mutation, class K5). Before, it was dropped with the child's flow, and releasing `t` ran `S`'s glue after `destroy g` (object-liveness). The task's `alloc_ref` writes the tracked arena it captures beside the body (R-Spawn).
//~ ERROR W-ClosureBorrow @36
//~ ERROR R-Spawn @36
//~ UNCHECKED violation object-liveness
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
struct G: destruct { v: Int } drop { event("gdrop") }
struct S: destruct { r: &G } drop { let v = self.r.v; event("sdrop") }
fn main[th: Threads, al: Alloc]() -> Int {
    let g = G { v: 1 };
    let t = tracked_arena[al]();
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit {
            let s = alloc_ref(t, S { r: &g });
        });
        ()
    };
    destroy g;
    destroy t;
    0
}
