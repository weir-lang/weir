// corpus.md §5.K.6 R-queue-shared-borrow ❌ W-Type, R-ContCapture
// `push` and `pop` write their queue, so neither goes through `&` (decision 301); a queue behind a borrow was already not the clause's to push into (R-ContCapture, *Owned continuations*).
//~ ERROR R-ContCapture @12
//~ ERROR W-Type @12
//~ ERROR W-Type @13
//~ ERROR R-ContCapture @14
effect Park { once op park() -> Unit; }
handler P[al: Alloc] for Park {
    once park() cont k {
        let q: Queue[Unit, once] = queue();
        let r = &q;
        push(*r, k);
        let k2 = pop(*r);
        resume k2(());
        drop_empty(q)
    }
}
fn main[al: Alloc]() -> Int {
    with p = P[al] { p.park() };
    0
}
