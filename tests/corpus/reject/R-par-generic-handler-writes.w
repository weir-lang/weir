// corpus.md §5.S.1 R-par-generic-handler-writes ❌ R-Par: the branches of a `par` each install a handler generic in `S` over the state's `&S`, whose clause writes what `S` reaches
// Each branch writes behind `S` through what the branches share (R-Par clause 5, R-Spawn clause 13, decision 16500). Unchecked: violation data-race.
//~ ERROR R-Par @17
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 9 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared {
    tail go() { with c = canon Cell<S> { c.bump(self.s) } }
}
effect Run { tail op run() -> Unit; }
handler Both<S: forget portable owned canon(Cell)>[th: Threads](s: &S) for Run shared cross {
    tail run() {
        let s = self.s;
        par[th] i in 0..2 { with g = W<S>(s) { g.go() } }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with r = Both<Ref[a] Node>[th](&y) { r.run() };
    y.v
}
