// corpus.md §5.R.3 A-exec-held-captures-own-cap ✅ `go[ex]` spawns a task that captures `ex` itself and infers `ex: portable`, which the `shared cross` `Loop` meets (decision 1331; value 0, trace `go, child`)
// A held task's R-Spawn failures blame the capture before the cross-thread dispatch (R-Spawn clause 18): a `local` handler never starts the task, since only a `cross` handler's clause writes `task(f)` (R-Held clause 2). Before, `go` inferred `ex: local`, which `Loop` does not meet (std gap G16, `spikes/stdlib/gaps/spawn_infers_local.weir`).
//~ OUTCOME value 0
//~ TRACE go, child
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op pause() -> Unit;
}
handler Loop(s: Slots[Unit, once]) for Exec shared cross {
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
