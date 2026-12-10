// corpus.md §5.K.59 R-unwind-guarded-child-capture-destroyed ❌ R-Escape: a task handed over in a guarded block reads `b`, which the block destroys before a call that may abort; the task runs until its executor's `with` ends, abort or not
// Under `NurseryOn` an abort ended the guarded expression's blocks, joining their cross-thread children there (`unwind`), so the abort at `maybe[c]()` was R-Escape too; a task is joined by no abort, only by its executor's `with` end, which is where the destroyed `b` it depends on is reported, once. Object-liveness monitor.
//~ ERROR R-Escape @44
//~ UNCHECKED violation object-liveness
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
handler Catch for Throw { raise throw(m: Str) { () } }
struct P: forget { x: Int }
fn maybe[t: Throw]() -> Unit { if coin() { t.throw("x") } else { () } }
fn main[th: Threads, a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 0 };
    with n = Exec[th](slots[a]()) {
        with c = Catch {
            {
                n.spawn(|| -> Unit { let y = b.x; () });
                destroy b;
                maybe[c]();
                ()
            } on_abort {};
        };
        ()
    };
    0
}
