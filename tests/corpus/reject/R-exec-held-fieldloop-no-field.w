// corpus.md §5.R.1 R-exec-held-fieldloop-no-field ❌ W-Move: a `cross` executor's `spawn` clause takes its `held` argument only in a `comptime for` over a struct with no field, so the task is never made and the linear value its literal moved in is never consumed (R-Held clauses 1, 4, W-Exit clause 8; decision 12800)
// Decision 12800 (found by review). The loop is judged as one that may repeat, whatever its trip count (W-Exit clause 8), so taking `f` in its body is W-Move at the loop. Unchecked, the loop runs no iteration and `x`, moved into the literal, is never consumed (linear monitor).
//~ ERROR W-Move @7
//~ UNCHECKED violation linear
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Two[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { comptime for g in fields<P0>() { slot_push_ready(self.s, task(f)) } }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
struct P0: forget copy { }
struct L: linear { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = L { v: 1 };
    with m = Two[th](slots[al]()) {
        m.spawn(move(x on_abort { discard x }) || -> Unit { discard x })
    };
    0
}
