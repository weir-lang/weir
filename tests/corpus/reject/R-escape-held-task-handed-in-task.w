// corpus.md §5.K.207 R-escape-held-task-handed-in-task ❌ R-Escape: a task hands an outer executor a task that borrows what was bound inside that executor's `with`
// A closure that hands on a task is told of what the task holds where it does: nothing bound since the executor. (decision 16722).
//~ ERROR R-Escape @13
//~ UNCHECKED violation cont-capture
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op wait() -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
struct B: forget { v: Int }
fn main[al: Alloc]() -> Int {
    with o = Solo(slots[al]()) { let b = B { v: 1 }; with e = Solo(slots[al]()) { e.spawn(|| -> Unit { o.spawn(|| -> Unit { b.v; }) }) } };
    0
}
