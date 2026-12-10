// corpus.md §5.R.3 A-exec-held-captures-own-cap-strict ✅ A-exec-held-captures-own-cap under a `shared strict cross` `Loop`: `go` infers `ex: portable`, not `any`, so the migrating executor meets it (decision 1401; value 0, trace `go, child`)
// The clause of `ex.spawn` holds its `held` argument, which borrows `ex`, across a migration (R-Migrate); a held task runs on another thread whether or not the clause migrates, so the failure blames the token's portability before the migration, as R-Spawn's does (R-Held clause 2). Before, `go` inferred `ex: any` beside `portable`, which no `strict` executor meets (std gap G16 under `netlib::pool::Pool`).
//~ OUTCOME value 0
//~ TRACE go, child
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op pause() -> Unit;
}
handler Loop(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
fn child[ex: Exec]() -> Unit { ex.pause(); event("child") }
fn go[ex: Exec]() -> Unit { ex.spawn(|| -> Unit { child[ex]() }); event("go") }
fn main[al: Alloc]() -> Int {
    with ex = Loop(slots[al]()) { go[ex]() };
    0
}
