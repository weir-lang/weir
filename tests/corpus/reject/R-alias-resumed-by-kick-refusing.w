// corpus.md §5.J R-alias-resumed-by-kick-refusing ❌ R-FrameAlloc: a function within `{ Exec, Alloc }` performs an executor's `kick`, whose `tail` clause resumes a task spawned outside it, and the table's backing refuses every `alloc`
// Was A-alias-resumed-by-kick, accepted with value `()` (decisions 5091, 5140). A task's frame is now a chunk taken by the table's backing `alloc` (R-FrameAlloc clause 1), so the backing's `alloc` is `tail` (clause 13) and `Refuse`'s `fallible` one is rejected at `slots[r]()` (decision 5481); no portable allocator serves storage without blocking, so the accepted shape is gone, and with it the case that killed `delete match arm K::ResumeRet{inst, ..} in row_check`, now killed by A-alias-resumed-by-child-kick. Unchecked, `task(f)` runs `Refuse`'s clause, whose abort leaves the allocator's nested run: ill-formed. Before: `kick`'s clause runs above `g` and resumes the task `spawn` queued, a continuation of `ex`'s `with`, outside `g`; the task's write is its own, charged where it is written (R-Clause clause 10, R-Spawn), so the `effect-row` monitor charges `g` nothing done above the resumed continuation (`K::ResumeRet`). The `Exec` capability's clause row is `{Alloc}` (`task`, and the table's backing `Refuse`, a `shared` allocator whose own row is empty: R-BoundSupply clause 2), held within `soft`; over the root `Alloc` it would be `{Alloc, block}` (decision 5140). Kills `delete match arm K::ResumeRet{inst, ..} in row_check` (decision 5091).
//~ ERROR R-FrameAlloc @20
//~ UNCHECKED ill-formed
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; tail op kick() -> Unit; }
handler Loop(s: Slots[Unit, once], mut q: Queue[Unit, once]) for Exec shared cross {
    tail spawn(f: fn() -> Unit) { push(self.q, task(f)) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally { drop_empty(self.q); slot_drop(self.s) }
}
handler Refuse for Alloc shared {
    fallible alloc(l: Layout) { abort(()) }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
limit soft = names only {Exec, Alloc} ground {};
fn g[ex: Exec]() -> Unit within soft { ex.kick() }
fn main[out: Stdout]() -> Unit {
    with r = Refuse {
        with ex = Loop(slots[r](), queue()) {
            ex.spawn(|| -> Unit { out.write("task\n") });
            g[ex]()
        }
    }
}
