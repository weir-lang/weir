// corpus.md §5.K.59 R-spawn-guard-run-restores-besides ❌ R-Spawn: code inside the guarded expression writes what a task reads, after an abort point that ran the guard
// R-spawn-region-field-child-body-write inside an `on_abort`: the guard runs at `g[c](2)`, and `r2.v = 5` after it still writes what the task reads (R-Spawn clause 14), the executor's body having suspended on the executor. Unchecked, the data-race monitor fires. (kills `delete ctx.besides.extend(besides); [stmt.delete_call]`)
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
struct Node: forget copy { v: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn g[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let r2 = r;
    with s = Exec[th](slots[al]()) {
        s.spawn(|| -> Unit { let x = r.v; if x == 5 { event("saw5") } else { event("saw0") } });
        s.yield_now();
        with c = Catch {
            {
                g[c](2);
                r2.v = 5
            } on_abort { () }
        }
    };
    r.v
}
