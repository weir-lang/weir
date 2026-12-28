// corpus.md §5.S.2 A-held-op-gives-one-branch-one-task ✅ `par` runs the one branch that the constant `W` says, which makes one task of the callback
//~ OUTCOME value 1
const W: Int = 1;
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler One[th: Threads](s: Slots[Unit, once]) for Exec shared cross {
    tail spawn(f: fn() -> Unit) { par[th] i in 0..W { slot_push_ready(self.s, task(f)) }; () }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
struct B: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let p = &mut b;
    with m = One[th](slots[al]()) { m.spawn(|| -> Unit { p.v = p.v +% 1 }) };
    b.v
}
