// corpus.md §5.S.1 A-par-handler-writes-behind-state-before ✅ R-Par: a clause writes behind its handler's type parameter before its `par`, whose branches read another field
// Control of R-par-handler-writes-behind-state: nothing runs beside the write, and a read of `self.n` is none (R-Spawn clause 12, decision 16530).
//~ OUTCOME value 99
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
handler H1<S: forget portable owned canon(Cell)>[th: Threads](s: &S, n: Int) for Go shared cross { tail go() { with c = canon Cell<S> { c.bump(self.s) }; par[th] ix in 0..2 { let k = self.n; () } } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H1<Ref[a] Node>[th](&y, 3) { g.go() };
    y.v
}
