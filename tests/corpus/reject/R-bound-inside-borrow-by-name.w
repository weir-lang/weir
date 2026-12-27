// corpus.md §5.K.207 R-bound-inside-borrow-by-name ❌ R-Bound: a borrow handed to a function that spawns a task on it is a local that borrows what ends before the executor
// `z` ends when what it borrows does, so `start`'s `inside(l)` asks where `b` is. (decision 16721).
//~ ERROR R-Bound @13
//~ UNCHECKED violation cont-capture
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op wait() -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
struct B: forget { v: Int }
fn start[ex: Exec](l: &B) -> Unit { ex.spawn(|| -> Unit { l.v; }) }
fn main[al: Alloc]() -> Int { with ex = Solo(slots[al]()) { let b = B { v: 5 }; let z = &b; start[ex](z) }; 0 }
