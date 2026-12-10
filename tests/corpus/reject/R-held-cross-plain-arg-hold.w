// corpus.md §5.K.151 R-held-cross-plain-arg-hold ❌ R-Bound: a `cross` op's clause holds its non-`held` argument, which borrows the spawner's `l`, across a migration: the failure blames the migration (`ex: any`), which the `strict` `Loop` does not meet
// Only a `held` argument of a `cross` op is a task, whose hold blames its referent first (decision 1401); `g` is a plain argument the clause holds, so the hold keeps the migration first, and `go` infers `ex: any` though `l` (`Out`) is portable (decision 1540). Static only: the clause never runs `g`. (kills `src/check/calls.rs` `replace && with ||` in `Checker::check_perform`'s `task`, which made every argument of a `cross` spawn a task)
//~ ERROR R-Bound @34
struct Hold: forget { f: fn() -> Unit }
effect Exec {
    tail op spawn(f: held fn() -> Unit, g: Hold) -> Unit;
    once op pause() -> Unit;
}
effect Lg {
    tail op log(n: Int) -> Unit;
}
handler Out for Lg shared {
    tail log(n: Int) { event("log") }
}
handler Loop(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit, g: Hold) { slot_push_ready(self.s, task(f)) }
    once pause() cont k { slot_push_ready(self.s, k) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn go[ex: Exec, l: Lg]() -> Unit { ex.spawn(|| -> Unit { event("t") }, Hold { f: || -> Unit { l.log(1) } }); event("go") }
fn main[al: Alloc]() -> Int {
    with l = Out {
        with ex = Loop(slots[al]()) { go[ex, l]() }
    };
    0
}
