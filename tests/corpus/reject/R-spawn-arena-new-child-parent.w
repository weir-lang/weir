// corpus.md §5.K.100 R-spawn-arena-new-child-parent ❌ R-Spawn: two tasks box through one arena's `alloc`
// R-region-write-alloc-race with `new[a.alloc]`: each task's allocation writes the arena's allocator state, a capture the two share, while the other may run (decision 774).
//~ ERROR R-Spawn @34
//~ ERROR R-Spawn @35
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
fn main[th: Threads, al: Alloc]() -> Unit {
    let a = arena[al]();
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { with a { let b = new[a.alloc] Node { v: 1 }; destroy[] b } });
        t.spawn(|| -> Unit { with a { let c = new[a.alloc] Node { v: 2 }; destroy[] c } })
    };
    destroy a
}
