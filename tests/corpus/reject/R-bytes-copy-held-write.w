// corpus.md §5.Z.2 R-bytes-copy-held-write ❌ R-Spawn: a `held` task writes the `Array[n] u8` local it names: its capture is a copy (R-Held clause 4), and a write of a captured local by a child that may run on another thread is refused, as for an `Int` (decision 4865)
// A-bytes-copy-held-snapshot with the task writing byte 0. The task's buffer is its own: declare it in the task. Unchecked the write lands in the task's copy and the parent reads 0.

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
//~ ERROR R-Spawn @30
fn main[th: Threads, al: Alloc]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    with ex = Pool[th](slots[al]()) {
        ex.spawn(|| -> Unit { byte_set(array_view_mut(&mut b), 0usize, 5u8) });
        ()
    };
    from<u8, Int>(byte_at(array_view(&b), 0usize))
}
