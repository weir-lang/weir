// corpus.md §5.S.1 R-spawn-callee-self-holder ❌ R-Loan
// As R-spawn-callee-aliased-mut with `e` reaching itself after an earlier `clear(&mut e)`: `p = &mut e` still writes `e`, which `&e` reaches (decision 316).
//~ ERROR R-Loan @43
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
enum E: forget copy { Bp(&Int), I(Int) }
fn clear(q: &mut E) -> Unit { *q = I(0) }
fn f[th: Threads, al: Alloc](r: &E, m: &mut E) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let y = *r; () });
        t.yield_now();
        *m = I(1)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let x = 5;
    let e = Bp(&x);
    if false { clear(&mut e) } else { () };
    let p = &mut e;
    f[th, al](&e, p);
    0
}
