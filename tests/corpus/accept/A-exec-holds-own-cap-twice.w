// corpus.md §5.R.1 A-exec-holds-own-cap-twice ✅ `twice[ex]` suspends on `ex` twice, holding `ex` across the first, and `outer[ex]` calls it: both serve the exclusive non-migrating `Inline` and the `shared strict cross` `Loop` (decision 1500; value 0, trace `twice, outer, twice, outer`)
// A token held across a migration by its own capability alone fails only with a supplied handler that both migrates and has a non-portable token, which neither `any` nor `portable` says of every handler a call may supply: the summary hands it to the caller (`holds_tokens`), which checks the one it supplies. Before, `twice` and `outer` inferred `ex: any`, which `Loop` does not meet (std gap G21, `spikes/stdlib/gaps/spawner_holds_across_spawn.weir`).
//~ OUTCOME value 0
//~ TRACE twice, outer, twice, outer
effect Exec { once op pause() -> Unit; }
handler Loop(s: Slots[Unit, once]) for Exec shared strict cross {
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
handler Inline(mut n: Int) for Exec { once pause() cont k { self.n = self.n +% 1; resume k(()) } }
fn twice[ex: Exec]() -> Unit { ex.pause(); ex.pause(); event("twice") }
fn outer[ex: Exec]() -> Unit { twice[ex](); event("outer") }
fn main[al: Alloc]() -> Int {
    with ex = Inline(0) { outer[ex]() };
    with ex = Loop(slots[al]()) { outer[ex]() };
    0
}
