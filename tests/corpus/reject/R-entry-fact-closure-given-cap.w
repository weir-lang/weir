// corpus.md §5.W.3 R-entry-fact-closure-given-cap ❌ R-EntryFact: a closure given a capability writes what its clause writes
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
fn need(x: Int) -> Int requires x < 10 { x }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared { tail go() { with c = canon Cell<S> { c.bump(self.s) } } }
fn main[al: Alloc]() -> Int {
    let acc = 0; let a = arena[al](); let y = alloc_ref(a, Node { v: 1 });
    let p = &*y; with g = W<Ref[a] Node>(&y) { if p.v < 10 { let f = fn[i: Go] || -> Unit { i.go() }; f[g](); acc = need(p.v); } else { () }; };
    acc
}
