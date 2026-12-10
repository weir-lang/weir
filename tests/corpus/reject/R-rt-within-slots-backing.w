// corpus.md §5.E R-rt-within-slots-backing ❌ R-BoundSupply: a `within realtime` block installs an executor over a `Slots` table made outside it over the root `Alloc`
// `task(f)` takes each frame through the table's backing (R-FrameAlloc clause 1), which the instance's clause row holds (R-BoundSupply clause 2) but its `with` does not charge: entering the instance runs that backing, so the block runs it and holds it to the limit (R-BoundSupply clause 7, decision 5861).
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; tail op kick() -> Unit; }
handler Loop(s: Slots[Unit, once], mut q: Queue[Unit, once]) for Exec shared cross {
    tail spawn(f: fn() -> Unit) { push(self.q, task(f)) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally { drop_empty(self.q); slot_drop(self.s) }
}
fn main[al: Alloc]() -> Unit {
    let s: Slots[Unit, once] = slots[al]();
    within realtime {
        with ex = Loop(s, queue()) {
            ex.spawn(|| -> Unit { event("task") });
            ex.kick()
        }
    }
}
