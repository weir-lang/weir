// corpus.md §5.R.1 R-exec-held-loop-takes-twice ❌ W-Move: a `cross` executor's `spawn` clause takes its `held` argument with `task(f)` at the head of a loop that runs twice, so the task runs twice, on two workers (R-Held clause 1, W-Exit clause 8; decision 12800)
// Decision 12800 (hole, found by spike: its route table). The loop's back edge has spent `f`, which its entry owns, so the next iteration uses it again (W-Exit clause 8); the check took the parameter's `fn` type for a copy's. Unchecked, the two tasks write `b.v` on two workers (data-race monitor).
//~ ERROR W-Move @9
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Two[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) {
        let c = 0;
        loop { slot_push_ready(self.s, task(f)); if c == 1 { break } else { () }; c = c +% 1 }
    }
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
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let p = &mut b;
    with m = Two[th](slots[al]()) {
        m.spawn(|| -> Unit { p.v = p.v +% 1 })
    };
    b.v
}
