// corpus.md §5.S.1 R-par-handler-writes-behind-state ❌ R-Par: the branches of a clause's `par` write behind its handler's type parameter `S` through the field `s: &S`
// A field's type names `S`, so `self` reaches the storage behind it as a local of that type does (R-Spawn clause 12, decision 16530); a function with the same body is R-Par too. Unchecked: violation data-race.
//~ ERROR R-Par @10
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
handler H1<S: forget portable owned canon(Cell)>[th: Threads](s: &S) for Go shared cross { tail go() { par[th] ix in 0..2 { with c = canon Cell<S> { c.bump(self.s) } } } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H1<Ref[a] Node>[th](&y) { g.go() };
    y.v
}
