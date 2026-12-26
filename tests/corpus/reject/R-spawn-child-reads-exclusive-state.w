// corpus.md §5.K.33 R-spawn-child-reads-exclusive-state ❌ R-Spawn: a clause of an exclusive receiver hands a task that may run on another thread a read of its state, which the handler holds and may write meanwhile
//~ ERROR R-Spawn @20
//~ UNCHECKED outcome
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool2[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
effect Poke { tail op poke() -> Int; }
handler HP[al: Alloc, th: Threads](h: &Int) for Poke {
    tail poke() {
        with ex = Pool2[th](slots[al]()) {
            ex.spawn(|| -> Unit { let z = *self.h; });
            ()
        };
        0
    }
}
fn main[al: Alloc, th: Threads]() -> Int {
    let n = 0;
    with c = HP[al, th](&n) { c.poke() }
}
