// corpus.md §5.S.1 R-spawn-repointed-unnamed-shared-holder ❌ R-Spawn: a task installs a handler over `s.r`, which `main` re-points at `d` after the hand-over while a grandchild task reads `d`; `q`, holding `&d.v`, is dead before the re-point
// The task was once checked with every local in scope as a capture, `q` among them, and `d` counted as behind `q` (decisions 1140, 1141). Ported to tasks of a two-worker `cross` executor (decision 13251): the holder is no `copy` struct, so a `held` literal captures it by reference (R-Held clause 5) and sees the re-point, unlike an `&mut` local, which it captures by value (R-Held clause 4). Unchecked: violation data-race.
//~ ERROR R-Spawn @48
//~ ERROR R-Spawn @51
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
    let s = P { r: &mut c.v };
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            with h = H(s.r) {
                t.spawn(|| -> Unit { let y = d.v; () });
                h.bump()
            }
        });
        s.r = &mut d.v;
        ()
    };
    c.v
}
