// corpus.md §5.R.1 R-exec-held-par-moved-capture ❌ R-Held: R-exec-held-par-two-branches with the task owning a linear value its literal moved in, which each of the two tasks consumes (R-Held clauses 1, 4; decision 12800)
// Decision 12800's second monitor: a moved capture is the task frame's, consumed once by the body (R-Held clause 4), and the `par` makes two tasks of one literal. Unchecked, the second task runs after the first spent the moved capture (object-liveness monitor).
//~ ERROR R-Held @7
//~ UNCHECKED violation object-liveness
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Two[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { par[th] i in 0..2 { slot_push_ready(self.s, task(f)) } }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
struct L: linear { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = L { v: 1 };
    with m = Two[th](slots[al]()) {
        m.spawn(move(x on_abort { discard x }) || -> Unit { discard x })
    };
    0
}
