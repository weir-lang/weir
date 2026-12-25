// corpus.md §5.S.1 R-fact-generic-handler-writes ❌ R-OverflowFact: a perform on a handler generic in `S` whose clause writes a field through `S` ends the facts of that field read through a borrow
// `p.len < p.cap` held before `g.go()`, whose clause sets `len` to the top of `u32` through `y` (R-OverflowFact clause 8, R-Spawn clause 13, decision 16500). Unchecked: violation fact.
//~ ERROR R-OverflowFact @18
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] V> { tail bump(s: &Ref[_] V) { (**s).len = 4294967295u32 } }
canon Cell<Ref[_] V> = RefCell;
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared {
    tail go() { with c = canon Cell<S> { c.bump(self.s) } }
}
fn main[al: Alloc]() -> u32 {
    let a = arena[al]();
    let y = alloc_ref(a, V { len: 1u32, cap: 4u32 });
    let p = &*y;
    with g = W<Ref[a] V>(&y) {
        if p.len < p.cap { g.go(); add_proved(p.len, 1u32) } else { 0u32 }
    }
}
