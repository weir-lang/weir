// corpus.md §5.S.1 R-spawn-repointed-struct-field-closure-callee ❌ R-Spawn: R-spawn-repointed-struct-field-closure-beside with the write made by a callee handed `s.r`
// What the argument lets `w` write is the same `value_writes` of the re-pointed `s`, which `f`, another target, hid `b` from (decision 1100). Ported to tasks of a two-worker `cross` executor (decision 13251): the holder is no `copy` struct, so a `held` literal captures it by reference (R-Held clause 5) and sees the re-point, unlike an `&mut` local, which it captures by value (R-Held clause 4). Unchecked: violation data-race.
//~ ERROR R-Spawn @51
//~ ERROR R-Spawn @53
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
fn w(p: &mut Int) -> Unit {
    *p = 1;
}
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
    let f = || -> Unit { () };
    let c = S { v: 0 };
    let s = P { r: &mut c.v };
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            t.spawn(|| -> Unit { let y = b.v; () });
            w(s.r)
        });
        s.r = &mut b.v;
        ()
    };
    c.v
}
