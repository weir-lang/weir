// corpus.md §5.E R-rt-within-task-frame ❌ R-Residual: a `within` block in an executor's clause makes a task, whose frame chunk comes through the table's backing
// `task(f)` takes the task's frame chunk through the backing of its handler's `Slots` table (R-FrameAlloc clause 1), which the clause does not see: it charges `Alloc` (R-Owner clause 7), which `names only {}` excludes (decision 6300). The `push` stores the task and allocates nothing.
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; tail op kick() -> Unit; }
handler Loop(s: Slots[Unit, once], mut q: Queue[Unit, once]) for Exec shared cross {
    tail spawn(f: fn() -> Unit) { within names only {} edges {} { push(self.q, task(f)) } }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally { drop_empty(self.q); slot_drop(self.s) }
}
fn main[al: Alloc]() -> Unit {
    with ex = Loop(slots[al](), queue()) {
        ex.spawn(|| -> Unit { event("task") });
        ex.kick()
    }
}
//| effect Exec {
//|     fn spawn(f: held fn());
//|     fn kick();
//| }
//| handler Loop(s: Slots<Unit, once>, mut q: Queue<Unit, once>): shared cross for Exec {
//|     fn spawn(f: fn()) {
//|         within names only {} edges {} {
//|             push(self.q, task(f))
//|         }
//|     }
//|     fn kick() {
//|         let k = pop(self.q);
//|         resume k(())
//|     }
//|     finally {
//|         drop_empty(self.q);
//|         slot_drop(self.s)
//|     }
//| }
//| fn main() with Alloc {
//|     with Loop(slots(), queue()) {
//|         spawn(|| event("task"));
//|         kick()
//|     }
//| }
