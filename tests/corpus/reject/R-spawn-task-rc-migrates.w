// corpus.md §5.H.5 R-spawn-task-rc-migrates ❌ R-Migrate

// A task holds `rc(1)` across a suspension on its executor, which may resume it on the other worker's thread (decision 323's `spawn_local` child, which ran in the spawning task and migrated with it, as a task of its own); unchecked, the task resumes on another thread and the migration monitor fires.
//~ ERROR R-Migrate @32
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
fn main[th: Threads, alloc: Alloc, fr: Free]() -> Unit {
    with x = Exec[th](slots[alloc]()) {
        x.spawn(|| -> Unit { let c = rc[alloc](1); x.yield_now() on_abort { destroy c }; let v = *c; destroy c; () })
    }
}
