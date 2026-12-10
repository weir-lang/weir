// corpus.md §5.U R-return-out-of-par ❌ R-Par
//~ ERROR R-Par @9

// `return` inside a `par` branch is rejected (R-Par).
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P[th: Threads](s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) {
        par[th] i in 0..1 {
            return ()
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
