// corpus.md §5.K.59 R-spawn-canonical-run-ref-write ❌ R-Spawn: a canonical consumer writes through a `Ref` handle in its value, which a task reads
// The consumer `undo` writes region `a`'s storage through `tx.r`; the run of the guard was a hand-written call that charged only what an `&mut` in the value reaches, not the consumer's region writes (`InstSummary::puts`). The guard is now the call `undo(tx)` checked where the abort runs it (decision 720), here in the executor's body after it suspended on the executor, once guarding that suspension and once a throw caught in the body. Data-race monitor.
//~ ERROR R-Spawn @42
//~ ERROR R-Spawn @43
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
handler Catch for Throw { raise throw(m: Str) { () } }
#[on_abort = undo]
struct Tx: linear { r: Ref[home] Node }
fn undo(tx: Tx) -> Unit { tx.r.v = 5; discard tx }
fn h[t: Throw](k: Int) -> Int { if k < 0 { t.throw("neg") } else { k } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let tx = Tx { r: r };
    with m = Exec[th](slots[al]()) {
        m.spawn(|| -> Unit { let y = r.v; if y == 5 { event("saw5") } else { event("saw1") } });
        m.yield_now() on_abort tx;
        with c = Catch { let k = h[c](0 -% 1) on_abort tx; discard tx }
    };
    0
}
