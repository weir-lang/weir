// corpus.md §5.O.5 R-spawn-borrow-into-affine ❌ R-Spawn

// The same (as R-migrate-borrow-op-arg) at a task's hand-over: `t.spawn(|| -> Unit { let x = *r; () })` with `r = &a.v`, `a` affine. `spawn_check` checks what each capture reaches through its origins (§8.12). Migration monitor. A task captures `r: &Int`, which points into an `affine` struct.
//~ ERROR R-Spawn @34
//~ UNCHECKED violation migration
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
struct A: forget affine { v: Int }
fn main[th: Threads, al: Alloc]() -> Unit {
    let a = A { v: 1 };
    let r = &a.v;
    with t = Exec[th](slots[al]()) { t.spawn(|| -> Unit { let x = *r; () }) }
}
