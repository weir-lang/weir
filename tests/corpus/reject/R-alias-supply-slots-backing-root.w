// corpus.md §5.J R-alias-supply-slots-backing-root ❌ R-BoundSupply: an executor whose `Slots` table is backed by the root `Alloc` (row `{block}`) is supplied to a function within `{ Exec, Alloc, diverge }`, which spawns a task on it
// The table carries its backing into `Drain`'s clause row, `{Alloc, block, diverge}` (R-BoundSupply clause 2, R-FrameAlloc clause 1; decision 5140); `task`'s `Alloc` atom alone was charged, and the program was accepted. Unchecked, `task` takes the task's frame from the root `Alloc` inside `rt`: effect-row.
//~ ERROR R-BoundSupply @15
//~ UNCHECKED violation effect-row
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
limit soft = names only {Exec, Alloc} ground {diverge};
fn rt[ex: Exec portable migrates cross]() -> Unit within soft { ex.spawn(|| -> Unit { () }) }
fn main[al: Alloc]() -> Int { with ex = Drain(slots[al]()) { rt[ex]() }; 1 }
