// corpus.md §5.S.2 R-bound-inside-held-task-of-a-parameters-field ❌ R-Bound: a task captures a local that borrows a field of what parameter `l` points to, so the parameter must be there until the executor ends
//~ ERROR R-Bound @25
//~ UNCHECKED violation cont-capture
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op wait() -> Unit;
}
handler Solo(s: Slots[Unit, once]) for Exec shared cross {
    once wait() cont k { slot_push_ready(self.s, k) } tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        loop { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { break } };
        slot_drop(self.s)
    }
}
struct B: forget { v: Int }
fn start[ex: Exec](l: &B) -> Unit { let z = &l.v; ex.spawn(|| -> Unit {
    *z;
}) }
fn main[al: Alloc]() -> Int {
    with ex = Solo(slots[al]()) {
        let b = B { v: 5 };
        start[ex](&b)
    };
    0
}
