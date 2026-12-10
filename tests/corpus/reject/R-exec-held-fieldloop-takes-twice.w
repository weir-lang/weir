// corpus.md §5.R.1 R-exec-held-fieldloop-takes-twice ❌ W-Move: a `cross` executor's `spawn` clause takes its `held` argument with `task(f)` in a `comptime for` over a struct's two fields, so the task runs twice, on two workers (R-Held clause 1, W-Exit clause 8; decision 12800)
// Decision 12800 (found by review: a field loop is a loop, whose back edge spends `f`, which its entry owns; the check took the parameter's `fn` type for a copy's). Unchecked, the two tasks write `b.v` on two workers (data-race monitor).
//~ ERROR W-Move @7
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Two[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { comptime for g in fields<P2>() { slot_push_ready(self.s, task(f)) } }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
struct B: forget { v: Int }
struct P2: forget copy { a: Int, b: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let p = &mut b;
    with m = Two[th](slots[al]()) {
        m.spawn(|| -> Unit { p.v = p.v +% 1 })
    };
    b.v
}
