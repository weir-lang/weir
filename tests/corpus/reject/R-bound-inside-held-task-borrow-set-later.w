// corpus.md §5.S.2 R-bound-inside-held-task-borrow-set-later ❌ R-Bound: a local is set to a borrow of a local of the executor's own body, then handed to code whose summary keeps it for a task that runs past that body
//~ ERROR R-Bound @28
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
fn start[ex: Exec](l: &B) -> Unit { ex.spawn(|| -> Unit {
    l.v;
}) }
fn main[al: Alloc]() -> Int {
    let w = B { v: 1 };
    with ex = Solo(slots[al]()) {
        let b = B { v: 5 };
        let z = &w;
        z = &b;
        start[ex](z)
    };
    0
}
