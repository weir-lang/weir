// corpus.md §5.R.3 R-exec-included-cap-holds-rc ❌ R-Bound: A-exec-included-cap-strict with `nap` holding an `Rc` across `c.sleep`: `nap` infers `c: any`, which `go`'s `ex` and the `strict` `Loop` do not meet
//~ ERROR R-Bound @33
// Comparing op migrations over the bound's ops (decision 1400) drops only what the callee cannot perform: a callee whose suspension really holds a non-portable value keeps its `any`, and the diagnostic names that R-Migrate constraint.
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
fn nap[c: Clock, al: Alloc, fr: Free]() -> Unit {
    let r = rc[al](5);
    c.sleep(1) on_abort { destroy r };
    let y = *r;
    destroy r;
    event("nap")
}
fn go[ex: Exec, al: Alloc, fr: Free]() -> Unit { nap[ex, al, fr](); event("go") }
fn main[al: Alloc, fr: Free]() -> Int {
    with ex = Loop(slots[al]()) { go[ex, al, fr]() };
    0
}
