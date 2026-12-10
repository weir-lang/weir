// corpus.md §5.K.161 R-spawn-repointed-block-shadowed-shared-holder ❌ R-Spawn: R-spawn-repointed-shadowed-shared-holder with the re-pointed `q` declared in an inner block, shadowing an outer `q`
// The name still denotes only the innermost `q` (decision 1640). The block holds the executor's `with`, so its `q` outlives the tasks. Ported to tasks of a two-worker `cross` executor (decision 13251): the holder is no `copy` struct, so a `held` literal captures it by reference (R-Held clause 5) and sees the re-point, unlike an `&mut` local, which it captures by value (R-Held clause 4). Unchecked: violation data-race.
//~ ERROR R-Spawn @49
//~ ERROR R-Spawn @52
//~ ERROR R-Spawn @55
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
struct S: forget { v: Int }
struct P: forget { r: &mut Int }
struct Q: forget { a: Int, r: &Int }
effect B {
    tail op bump() -> Unit;
}
handler H(mut p: &mut Int) for B {
    tail bump() {
        *self.p = 1;
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let d = S { v: 0 };
    let q = Q { a: 0, r: &d.v };
    let c = S { v: 0 };
    let u = {
        let q = P { r: &mut c.v };
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit {
                with h = H(q.r) {
                    t.spawn(|| -> Unit { let y = d.v; () });
                    h.bump()
                }
            });
            q.r = &mut d.v;
            ()
        }
    };
    c.v
}
