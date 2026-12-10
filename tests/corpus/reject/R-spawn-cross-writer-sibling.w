// corpus.md §5.S.1 R-spawn-cross-writer-sibling ❌ R-Spawn

// Two tasks, the first writing `b.v`, the second reading it: only the writer's hand-over is reported; a task's own writes are R-Spawn clause 14's at its hand-over and are not counted again at the later one (decision 148; kills deleting the `l.elsewhere` arm of `held_writes`). Unchecked: violation data-race.
//~ ERROR R-Spawn @32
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
struct B: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int { let b = B { v: 0 }; with m = Exec[th](slots[al]()) {
    m.spawn(|| -> Unit { b.v = 1 });
    m.spawn(|| -> Unit { let y = b.v; () })
}; b.v }
