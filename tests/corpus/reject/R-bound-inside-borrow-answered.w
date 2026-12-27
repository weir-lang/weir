// corpus.md §5.K.207 R-bound-inside-borrow-answered ❌ R-Bound: as R-bound-inside-borrow-by-name, the borrow being a call's answer
// A call answers with a borrow of what its signature lends. (decision 16721).
//~ ERROR R-Bound @14
//~ UNCHECKED violation cont-capture
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op wait() -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
struct B: forget { v: Int }
fn start[ex: Exec](l: &B) -> Unit { ex.spawn(|| -> Unit { l.v; }) }
fn same(l: &B) -> &B { l }
fn main[al: Alloc]() -> Int { with ex = Solo(slots[al]()) { let b = B { v: 5 }; start[ex](same(&b)) }; 0 }
