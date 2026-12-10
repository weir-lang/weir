// corpus.md §5.U R-break-out-of-par ❌ R-Par
//~ ERROR R-Par @10

// `break` inside a `par` branch targeting a `loop` outside the `par` is rejected: a `par` branch is a thread, and no structured exit may leave it (R-Par).
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P[th: Threads](s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) {
        loop {
            par[th] i in 0..1 {
                break
            }
        }
    }
    finally {
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with ex = P[th](slots[al]()) { () };
    0
}
