// corpus.md §5.L.7 R-spawn-guard-write-forms ❌ R-Spawn

// Every form of write an `on_abort` block makes counts against a task its guarded expression handed over, the abort coming from a later argument (decision 306): a field assignment, a let-bound closure that writes, an `&mut` handed to a callee, and an outer guard around an inner one; `w`, written before the hand-over, is reported where it is defined as well. The executor's body suspended on the executor first, so the other worker runs the tasks beside it.
//~ ERROR R-Spawn @42
//~ ERROR R-Spawn @47
//~ ERROR R-Spawn @48
//~ ERROR R-Spawn @49
//~ ERROR R-Spawn @54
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
struct P: forget { x: Int }
struct I: forget { v: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn both(a: Unit, b: Unit) -> Unit { () }
fn set(q: &mut Int) -> Unit { *q = 1; }
fn main[th: Threads, al: Alloc]() -> Int {
    let p = P { x: 0 };
    let i = I { v: 0 };
    let w = || -> Unit { i.v = 2; };
    with n = Exec[th](slots[al]()) {
        n.yield_now();
        with c = Catch {
            both(n.spawn(|| -> Unit { let y = p.x +% i.v; () }), c.throw("a")) on_abort {
                p.x = 4;
                w();
                set(&mut i.v);
            }
        };
        with c = Catch {
            (both(n.spawn(|| -> Unit { let y = i.v; () }), c.throw("b")) on_abort { () }) on_abort {
                i.v = 3;
            }
        }
    };
    p.x +% i.v
}
