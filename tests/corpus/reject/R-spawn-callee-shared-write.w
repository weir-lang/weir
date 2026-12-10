// corpus.md §5.S.1 R-spawn-callee-shared-write ❌ W-Type
// `store` writes `dst.n` through its shared `&S` parameter while a task reads `b.n`; R-Spawn counts only `&mut`s as writers handed to a callee (clause 16), so storage behind `&` is read-only (decision 301). The two sides are two tasks.
//~ ERROR W-Type @30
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
struct S: forget { n: Int }
fn store(dst: &S, v: Int) -> Unit { dst.n = v; }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = S { n: 0 };
    with m = Exec[th](slots[al]()) {
        m.spawn(|| -> Unit { let y = b.n; () });
        m.spawn(|| -> Unit { store(&b, 1) })
    };
    b.n
}
