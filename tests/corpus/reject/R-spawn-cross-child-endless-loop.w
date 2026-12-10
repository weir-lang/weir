// corpus.md §5.L.7 R-spawn-cross-child-endless-loop ❌ R-Escape: a task reads `b`, `destroy b` follows, and the executor's body then runs a `loop` no `break` leaves, so the `with` never ends
// Decision 3667 (hole, found by review during the R-Escape simplification attempt, decision 3660). A task keeps running while the path never ends its executor's `with`, which `path_dies` checks (decision 306); `check_loop` marked the path dead without it. With `halt()` (a `fn` returning `!`) for the `loop` it was rejected. The executor runs its tasks only after its body, which never ends, so no run reaches the read.
//~ ERROR R-Escape @35
//~ UNCHECKED inconclusive fuel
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
struct P: forget { x: Int }
fn main[th: Threads, al: Alloc, f: Free]() -> Int {
    let b = new[al] P { x: 0 };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let y = b.x; () });
        destroy b;
        loop {}
    };
    0
}
