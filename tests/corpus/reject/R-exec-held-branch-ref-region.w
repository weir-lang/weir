// corpus.md §5.R.1 R-exec-held-branch-ref-region ❌ R-Escape

// As R-exec-held-ref-region with the spawn in one branch of an `if`: the pending task still reads through `r` when `finally` runs it, after `destroy s` released the region (decision 284). Region-liveness monitor.
//~ ERROR R-Escape @24
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let r = alloc_ref(s, P { x: 1 });
    with ex = Pool(slots[al]()) {
        if coin() { ex.spawn(|| -> Unit { let v = r.x; event("task") }) } else { () };
        destroy s;
        ()
    };
    0
}
