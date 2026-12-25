// corpus.md §5.S.1 A-fact-generic-handler-scalar ✅ R-OverflowFact: a perform on a handler generic in `S`, at `Int`, keeps the facts of a field read through a borrow
// Control of R-fact-generic-handler-writes (R-Spawn clause 13, decision 16500).
//~ OUTCOME value 2
struct V: forget copy { len: u32, cap: u32 }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler IntCell for Cell<Int> { tail bump(s: &Int) { () } }
canon Cell<Int> = IntCell;
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared {
    tail go() { with c = canon Cell<S> { c.bump(self.s) } }
}
fn main[al: Alloc]() -> u32 {
    let a = arena[al]();
    let y = alloc_ref(a, V { len: 1u32, cap: 4u32 });
    let p = &*y;
    let n = 3;
    with g = W<Int>(&n) {
        if p.len < p.cap { g.go(); add_proved(p.len, 1u32) } else { 0u32 }
    }
}
