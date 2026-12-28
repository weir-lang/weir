// corpus.md §5.S.2 R-held-op-gives-a-named-width-of-branches-one-task ❌ R-Held: `par` runs as many branches as the constant `W` says, and each makes a task of the one callback
//~ ERROR R-Held @7
//~ UNCHECKED violation data-race
const W: Int = 2;
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit;  }
handler Two[th: Threads](s: Slots[Unit, once], n: Int) for Exec shared cross {
    tail spawn(f: fn() -> Unit) { par[th] i in 0..W { slot_push_ready(self.s, task(f)) }; () }
    
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
struct B: forget { v: Int }
struct L: linear { v: Int }
struct P2: forget copy { a: Int, b: Int }
struct P1: forget copy { a: Int }
struct P0: forget copy { }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 }; let p = &mut b;
    with m = Two[th](slots[al](), 2) {
        m.spawn(|| -> Unit { p.v = p.v +% 1 });
        ()
    };
    b.v
}
