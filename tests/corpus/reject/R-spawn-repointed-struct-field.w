// corpus.md §5.S.1 R-spawn-repointed-struct-field ❌ R-Spawn: a task installs a handler over the struct's `r` field; `main` re-points the field at `b` after the hand-over, so the handler's write lands on `b`, which a grandchild task reads
// Ported to tasks of a two-worker `cross` executor (decision 13251): the holder is no `copy` struct, so a `held` literal captures it by reference (R-Held clause 5) and sees the re-point, unlike an `&mut` local, which it captures by value (R-Held clause 4). Both sides are tasks (decision 12721): the grandchild task's read and the handler's write run on the two workers. Unchecked: violation data-race.
//~ ERROR R-Spawn @47
//~ ERROR R-Spawn @50
//~ ERROR R-Spawn @53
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
    let b = S { v: 0 };
    let c = S { v: 0 };
    let s = P { r: &mut c.v };
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            with h = H(s.r) {
                t.spawn(|| -> Unit { let y = b.v; () });
                h.bump()
            }
        });
        s.r = &mut b.v;
        ()
    };
    c.v
}
