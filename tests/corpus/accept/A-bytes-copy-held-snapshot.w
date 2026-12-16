// corpus.md §5.Z.1 A-bytes-copy-held-snapshot ✅ R-Held: a `held` literal captures a `Array[n] u8` local by value, as any `copy` value (R-Held clause 4): the task reads the bytes as they were at the hand-over, and the parent writes the local beside it (decision 4865; before it the task borrowed `b`, and the parent's write beside it was R-Spawn)
// The task stores its copy's byte 0 (2) in `got`; the parent then writes 9 into `b`. Every path: `2 * 10 + 9` → 29. R-bytes-copy-held-write is the task writing its capture.

// --- shared setup ---
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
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
//~ OUTCOME value 29
//~ EVERY value 29
fn main[th: Threads, al: Alloc]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    byte_set(array_view_mut(&mut b), 0usize, 2u8);
    let got = atomic(0);
    with ex = Pool[th](slots[al]()) {
        ex.spawn(|| -> Unit { atomic_store(&got, from<u8, Int>(byte_at(array_view(&b), 0usize)), SeqCst) });
        byte_set(array_view_mut(&mut b), 0usize, 9u8);
        ()
    };
    atomic_load(&got, SeqCst) *% 10 +% from<u8, Int>(byte_at(array_view(&b), 0usize))
}
