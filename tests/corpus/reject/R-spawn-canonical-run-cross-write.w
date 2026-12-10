// corpus.md §5.K.59 R-spawn-canonical-run-cross-write ❌ R-Spawn: a canonical consumer writes, through its value, what a task reads
// `undo` writes `s.n` through `tx.m` where the guard runs, in the executor's body after it suspended on the executor, once guarding that suspension and once a throw caught in the body, while the task reading `s.n` may run on the other worker (R-Spawn). Unchecked, the data-race monitor fires. (kills `delete self.cross_write(ctx, state, &t, vspan, msg); [stmt.delete_call]`)
//~ ERROR R-Spawn @41
//~ ERROR R-Spawn @42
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
struct S: forget { a: Int, n: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
#[on_abort = undo]
struct Tx: linear { m: &mut Int }
fn undo(tx: Tx) -> Unit { *tx.m = 5; discard tx }
fn h[t: Throw](k: Int) -> Int { if k < 0 { t.throw("neg") } else { k } }
fn main[th: Threads, al: Alloc]() -> Int {
    let s = S { a: 1, n: 2 };
    let tx = Tx { m: &mut s.n };
    with m = Exec[th](slots[al]()) {
        m.spawn(|| -> Unit { let y = s.n; if y == 5 { event("saw5") } else { event("saw2") } });
        m.yield_now() on_abort tx;
        with c = Catch { let k = h[c](0 -% 1) on_abort tx; discard tx }
    };
    s.n
}
