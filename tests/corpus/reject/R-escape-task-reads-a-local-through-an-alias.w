// corpus.md §5.S.2 R-escape-task-reads-a-local-through-an-alias ❌ R-Bound: `z` borrows `l.v`, and the task that captures it runs after `b` has ended
//~ ERROR R-Bound @14
//~ UNCHECKED violation cont-capture
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
struct B: forget { v: Int }
fn start[t: Tasks](l: &B) -> Unit { let z = loop { break { &l.v } }; t.spawn(|| -> Unit { let k = *z; () }) }
fn main[al: Alloc]() -> Int { with t = Exec(slots[al]()) { let b = B { v: 5 }; start[t](&b) }; 0 }
