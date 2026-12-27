// corpus.md §5.K.207 R-escape-held-task-param-holds-borrow ❌ R-Escape: a task handed to a capability parameter captures a parameter that holds a borrow in a field
// No bound can name what lies behind such a parameter. (decision 16722).
//~ ERROR R-Escape @13
//~ UNCHECKED violation cont-capture
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op wait() -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
struct B: forget { v: Int }
struct R: forget copy { r: &B }
fn start[ex: Exec](l: R) -> Unit { ex.spawn(|| -> Unit { l.r.v; }) }
fn main[al: Alloc]() -> Int { with ex = Solo(slots[al]()) { let b = B { v: 5 }; start[ex](R { r: &b }) }; 0 }
