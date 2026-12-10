// corpus.md §5.K.145 A-slot-done-nothing-running-halts ✅ R-Par: `slot_done` with no continuation taken on any thread halts
// `finally` calls `slot_done` on a table nothing was taken from: no thread's running count is positive, so the run halts (core.md §4 "Threads"), as `pop` of an empty queue. (kills `src/interp/slots.rs:234:46: replace > with >=`, `237:67: replace > with ==` and `replace > with >=` in `M::slot_op`, each of which decrements an empty count)
//~ OUTCOME halt "`slot_done` with nothing running"
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        slot_done(self.s);
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with ex = Pool(slots[al]()) { () };
    1
}
