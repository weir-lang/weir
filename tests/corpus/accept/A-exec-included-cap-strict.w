// corpus.md §5.R.3 A-exec-included-cap-strict ✅ `go[ex: Exec]` supplies `ex` for `nap[c: Clock]` (`effect Exec : Clock`) under a `shared strict cross` `Loop`: the migration of `Exec`'s own `spawn` is not one `Clock`'s bound admits or excludes (decision 1400; value 0, trace `nap, go`)
// A capability parameter is performed through its own effect's ops only, so R-Bound compares the op-migration components (`holds_args`, `inline`, `pins_args`) over the bound's ops. Before, `go`'s `ex`, bounded at every migration of `Exec`'s ops, missed `nap`'s inferred bound by `spawn`'s `holds_args`, an `any` with no constraint behind it ("`c: any`, as declared"), and `go` inferred `ex: any` (std gap G19, `spikes/stdlib/gaps/migrating_supplies_included.weir`).
//~ OUTCOME value 0
//~ TRACE nap, go
effect Clock { once op sleep(d: Int) -> Unit; }
effect Exec : Clock {
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Loop(s: Slots[Unit, once]) for Exec shared strict cross {
    once sleep(d: Int) cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
fn nap[c: Clock]() -> Unit { c.sleep(1); event("nap") }
fn go[ex: Exec]() -> Unit { nap[ex](); event("go") }
fn main[al: Alloc]() -> Int {
    with ex = Loop(slots[al]()) { go[ex]() };
    0
}
